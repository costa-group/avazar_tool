
use num_bigint_dig::BigInt;
use std::collections::{HashMap, HashSet, BTreeMap};
use std::hash::Hash;
use circom_algebra::algebra::Constraint;
use utils::read_original_structure::read_original_structure;
use utils::structure::*;
use utils::small_utilities::DecomposeOptions;
use solvers_interface::{PossibleResult, PossibleSolver};
use crate::Input;
use crate::determinism::modular_reasoning::check_tags;
use clustering::decompose_circuit::decompose_node;
use utils::small_utilities::{GraphBackend, EquivalenceMode, ClusteringPreprocessing};
use crate::processing_utils::*;
use crate::report;
use utils::read_correspondence::read_signal_correspondence;
use solvers_interface::PossibleResult::VERIFIED;
use std::fs::File;
use std::io::BufWriter;
use std::path::Path;

pub struct ResultInfoDeterminism{
    previously_verified_nodes: HashSet<usize>,
    verified_nodes: HashSet<usize>,
    failed_nodes: HashSet<usize>,
    unknown_nodes: HashSet<usize>,
    unknown_undivisible_nodes: HashSet<usize>,
    pub studied_nodes: HashMap<usize, PossibleResult>,
    total_constraints: usize,
    verified_constraints: usize,
    fails_original_templates: Option<HashSet<String>>,// include which constraints fail in each component or not?
    number_unverified_orig_constraints: Option<usize>, // the number of constraints included in the unverified templates
    number_unverified_orig_constraints_noreps: Option<usize>, // the number of constraints included in the unverified templates
    unverified_nodes_to_templates: Option<HashMap<usize, HashSet<String>>>,
    unverified_nodes_to_nodes: Option<HashMap<usize, HashSet<usize>>>,

}

pub fn prove_safety(user_input: Input) -> Result<(), ()> {
    let original_file = user_input.input_r1cs
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("")
        .to_string();

    let (constraints,
        signals,
        n_outputs,
        n_inputs,
        field
    ) = process_constraints(&user_input.input_r1cs);
    
    // Read the structure
    let mut structure  = if user_input.input_structure.is_some(){
        let input_str = &format!("{}", user_input.input_structure.as_ref().unwrap().display());
        read_structure(input_str).unwrap()
    } else{
        generate_empty_structure(constraints.len(), signals.len(), n_outputs, n_inputs)
    };

    let (
        mut nodeid2pos, 
        local_equivalence_classes, 
        structural_equivalence_classes,
        mut max_node_id
    ) = process_structure(&structure);

    let timeout: u64 = user_input.timeout;
    let apply_deduction_assigned: bool = user_input.apply_deduction_assigned;
    let include_niaz3_in_all: bool = user_input.include_niaz3_in_all;
    let apply_predecessors: bool = user_input.apply_predecessors;
    let apply_bidirectional: bool = user_input.apply_bidirectional;




    let starting_constraints = if user_input.original_structure.is_some(){
        let init_constraints = read_original_structure(user_input.original_structure.as_ref().unwrap()).unwrap();
        Some(init_constraints)
    } else{
        None
    };

    let equivalence_mode = match user_input.equivalence_mode{
        0 => EquivalenceMode::None,
        1 => EquivalenceMode::Local,
        2 => EquivalenceMode::Total,
        _ => unreachable!()
    };
    

    let (pos_to_signal_name, signal_name_to_pos) = if user_input.input_correspondence.is_some(){
        let input_correspondence_str = &format!("{}", user_input.input_correspondence.as_ref().unwrap().display());
        read_signal_correspondence(input_correspondence_str).unwrap()
    } else{
        (HashMap::new(), HashMap::new())
    };


    let clustering_size = user_input.clustering_size;
    let target_size = user_input.target_size;

    
    let mut results = ResultInfoDeterminism{
        previously_verified_nodes: HashSet::new(),
        verified_nodes: HashSet::new(),
        failed_nodes: HashSet::new(),
        unknown_nodes: HashSet::new(),
        unknown_undivisible_nodes: HashSet::new(),
        studied_nodes: HashMap::new(),
        total_constraints: 0,
        verified_constraints: 0,
        fails_original_templates: None,
        number_unverified_orig_constraints: None,
        number_unverified_orig_constraints_noreps: None,
        unverified_nodes_to_templates:None,
        unverified_nodes_to_nodes: None
    };


    for node in structure.nodes.iter().rev(){
        process_node(&node,
            &structure,
            &constraints,
            &local_equivalence_classes,
            &structural_equivalence_classes,
            &nodeid2pos,
            &pos_to_signal_name,
            &field,
            timeout,
            user_input.solver_option,
            apply_deduction_assigned,
            include_niaz3_in_all,
            apply_predecessors,
            apply_bidirectional,
            &mut results,
            user_input.extra_rounds,
            user_input.limit_size,
            user_input.flag_verbose,
            &original_file,
        );
    }

    let mut to_study_again = if clustering_size != 0{
        reconsider_big_nodes(&structure, &nodeid2pos, &mut results, clustering_size)
    } else{
        Vec::new()
    };

    while !to_study_again.is_empty(){
        for node_id in to_study_again{
            decompose_and_study(
                node_id,
                &mut structure,
                &constraints,
                &pos_to_signal_name,
                &mut nodeid2pos,
                &mut max_node_id,
                &field,
                timeout,
                user_input.solver_option,
                equivalence_mode,
                target_size,
                apply_deduction_assigned,
                include_niaz3_in_all,
                apply_predecessors,
                apply_bidirectional,
                &mut results,
                user_input.extra_rounds,
                user_input.limit_size,
                user_input.flag_verbose,
                &original_file,
            );
        }
        to_study_again = reconsider_big_nodes(&structure, &nodeid2pos, &mut results, clustering_size);
    }
    


    // Just to compute extra info (constraints and original structure)
    compute_info_constraints(&mut results, &structure, &nodeid2pos);

    if starting_constraints.is_some(){
        compute_info_fails_original_template(
            &mut results, 
            &structure, 
            &nodeid2pos, 
            starting_constraints.as_ref().unwrap(),
        );
    }

    // print the results
    print_pretty_results(&results, &structure, &nodeid2pos);

    if let Some(report_path) = &user_input.report_output {
        let rep = build_determinism_report(&user_input, &results, &structure, &nodeid2pos);
        report::write_report(&rep, report_path);
    }

    if let Some(json_output) = &user_input.json_output {
        export_to_json_results(&results, json_output)
    }

    Result::Ok(())
}

fn process_node(
    node: &NodeInfo,
    structure: &StructureInfo,
    constraints: &Vec<Constraint<usize>>,
    local_equivalence_classes: &HashMap<usize, usize>,
    structural_equivalence_classes: &HashMap<usize, usize>,
    //studied_eq_classes: &mut HashMap<usize, PossibleResult>,
    nodeid2pos: &HashMap<usize, usize>,
    signals_names: & HashMap<usize, String>,
    field: &BigInt,
    timeout: u64,
    solver: PossibleSolver,
    apply_deduction_assigned: bool,
    include_niaz3_in_all: bool,
    apply_predecessors: bool,
    apply_bidirectional: bool,
    results: &mut ResultInfoDeterminism,
    extra_rounds: usize,
    limit_size: usize,
    verbose: bool,
    original_file: &str,
) {

    // To not study the custom templates
    if node.is_custom{
        println!("Not studying node {}: {} --> custom template ", node.node_id, node.node_name);
        results.studied_nodes.insert(node.node_id, PossibleResult::NOTHING);
        return;
    }

    // To add the templates already verified 
    if node.is_deterministic{
        println!("Not studying node {}: {} --> already verified ", node.node_id, node.node_name);
        results.studied_nodes.insert(node.node_id, PossibleResult::VERIFIED);
        results.previously_verified_nodes.insert(node.node_id);

        return;
    }

    if results.studied_nodes.contains_key(&node.node_id) {
        // If the node has already been studied, we skip it.
        return;
    }

    if node.constraints.len() > limit_size{
        println!("Not considering node {} because it is too big", node.node_id);
        results.studied_nodes.insert(node.node_id, PossibleResult::UNKNOWN);
        results.unknown_nodes.insert(node.node_id);
    }

    //println!("LOG: Considering node {} with {} constraints", node.node_id, node.constraints.len());
    let no_abstract_fails = false;
            
    // If the equivalence class of the node has not been studied, we process it.
    let (result, _, n_rounds, _extra_rounds_helped, logs, included_nodes) = check_tags(
        node,
        &field,
        timeout,
        &structure.nodes,
        &nodeid2pos,
        &constraints,
        signals_names,
        solver,
        apply_deduction_assigned,
        include_niaz3_in_all,
        apply_predecessors,
        apply_bidirectional,
        no_abstract_fails,
        results,
        extra_rounds,
        verbose,
        original_file,
    );
        
        for log in logs{
            println!("{}", log);
        }

    // check if one of the children is verified using the parent. If so, do not generalize to any class
    let mut verified_child = false;
    if result == VERIFIED && no_abstract_fails{
        for id_included in included_nodes{

            if results.studied_nodes.contains_key(&id_included){

                let prev_result = results.studied_nodes.get_mut(&id_included).unwrap();
                match prev_result{
                    PossibleResult::VERIFIED =>{
                    },
                    PossibleResult::NOTHING =>{
                    },
                    PossibleResult::FAILED =>{
                    	println!("Child node {} becomes safe when considering father constraints", id_included);
                        results.failed_nodes.remove(&id_included);
                        results.verified_nodes.insert(id_included);

                        *prev_result = VERIFIED; 
                        verified_child = true;
                    },
                    PossibleResult::UNKNOWN =>{
                        println!("Child node {} becomes safe when considering father constraints", id_included);
                        results.unknown_nodes.remove(&id_included);
                        results.failed_nodes.remove(&id_included);
                        results.verified_nodes.insert(id_included);

                        *prev_result = VERIFIED;
                        verified_child = true;
                    },
                    _ => unreachable!(),
                }	
            }
        }
    }

        
    if n_rounds == 0{
    	// No need to study children, can generalize to all the local equivalence class
    	 let id_class = local_equivalence_classes.get(&node.node_id).unwrap();
         let local_eq_class = &structure.local_equivalency[*id_class];
         update_result_for_class(&result, local_eq_class, results);
    } else if !verified_child{
        // Considering children, only generalize to the structural equivalence class
         let id_class = structural_equivalence_classes.get(&node.node_id).unwrap();
         let structural_eq_class = &structure.structural_equivalency[*id_class];
        update_result_for_class(&result, structural_eq_class, results);
    } else{
        update_result_for_class(&result, &vec![node.node_id], results);
    }

}


fn decompose_and_study(
    node_id: usize,
    structure: &mut StructureInfo,
    constraints: &Vec<Constraint<usize>>,
    signals_names: & HashMap<usize, String>,
    nodeid2pos: &mut HashMap<usize, usize>,
    max_node_id: &mut usize,
    field: &BigInt,
    timeout: u64,
    solver: PossibleSolver,
    equivalence_mode: EquivalenceMode,
    target_size: usize,
    apply_deduction_assigned: bool,
    include_niaz3_in_all: bool,
    apply_predecessors: bool,
    apply_bidirectional: bool,
    results: &mut ResultInfoDeterminism,
    extra_rounds: usize,
    limit_size: usize,
    verbose: bool,
    original_file: &str,
) {
    //println!("LOG: Reconsidering again node {}", node_id);
    let node_info = structure.nodes.get(*nodeid2pos.get(&node_id).unwrap()).unwrap();

    //print_node_info(node_info, constraints);
    let mut constraints_original_index = Vec::new();
    let mut constraints_copy = Vec::new();
    for c_id in &node_info.constraints{
        let c = &constraints[*c_id];
        let interface_aux_constraint = (
            c.a().clone(),
            c.b().clone(),
            c.c().clone()
        );
        constraints_original_index.push(*c_id);
        constraints_copy.push(
            interface_aux_constraint
        );
    }

    let decompose_options = DecomposeOptions {
        target_size: Some(target_size as f64),
        equivalence_mode: equivalence_mode,
        inverse_coni_mapping: Some(&constraints_original_index),
        ..Default::default()
    };

    let structure_reader = decompose_node(
        field, 
        &constraints_copy, 
        &node_info.input_signals, 
        &node_info.output_signals,
        decompose_options
    );  


    let mut new_structure = transform_structure_reader(structure_reader);
    let (new_nodeid2pos, 
        local_equivalence_classes, 
        structural_equivalence_classes,
        new_max_node_id
    ) = process_structure(&new_structure);

    println!("LOG: node decomposed in {} new nodes", new_nodeid2pos.len());

    let mut new_results = ResultInfoDeterminism{
        previously_verified_nodes: HashSet::new(),
        verified_nodes: HashSet::new(),
        failed_nodes: HashSet::new(),
        unknown_nodes: HashSet::new(),
        unknown_undivisible_nodes: HashSet::new(),
        studied_nodes: HashMap::new(),
        total_constraints: 0,
        verified_constraints: 0,
        fails_original_templates: None,
        number_unverified_orig_constraints: None,
        number_unverified_orig_constraints_noreps: None,
        unverified_nodes_to_templates:None,
        unverified_nodes_to_nodes:None,

    };

    if new_structure.nodes.len() == 1{
        // in this case the clustering is not performing any changes -> add as unknown and do not divide
		println!("LOG: case node not divided, no studying again");
        results.studied_nodes.insert(node_id, PossibleResult::UNKNOWN);
		results.unknown_undivisible_nodes.insert(node_id);
        return;
    }

    for node in &new_structure.nodes{
        if node.constraints.len() == 0{
            //println!("LOG: printing info node with 0 constraints");
            //print_node_info(node, constraints);
        }

        process_node(node,
            &new_structure,
            &constraints,
            &local_equivalence_classes,
            &structural_equivalence_classes,
            &new_nodeid2pos,
            signals_names,
            &field,
            timeout,
            solver,
            apply_deduction_assigned,
            include_niaz3_in_all,
            apply_predecessors,
            apply_bidirectional,
            &mut new_results,
            extra_rounds,
            limit_size,
            verbose,
            original_file,
        );
    }

    println!("LOG: studied the new nodes -> verified {}", new_results.verified_nodes.len());

    let mut index = 0;
    for (node_id, result) in new_results.studied_nodes{
        // add the new nodes to the initial structure
        let pos_id = *new_nodeid2pos.get(&node_id).unwrap();

        let node_info = new_structure.nodes.get_mut(pos_id).unwrap();
        let new_node_id = node_info.node_id + *max_node_id;  // to get a unique node id
        node_info.node_id = new_node_id;
        nodeid2pos.insert(new_node_id, structure.nodes.len() + index);
        index += 1;

        // add the new results to the previous ones
        results.studied_nodes.insert(new_node_id, result.clone());
		match result{
			PossibleResult::VERIFIED =>{
				results.verified_nodes.insert(new_node_id);
			},
			PossibleResult::FAILED =>{
				results.failed_nodes.insert(new_node_id);
			},
			PossibleResult::UNKNOWN =>{
				results.unknown_nodes.insert(new_node_id);
			},
			_ => unreachable!(),
		}	
    }   
    structure.nodes.append(&mut new_structure.nodes);


    *max_node_id += new_max_node_id;

    //println!("Added the info to the results");

}
// To get the nodes that were too big and need to be studied again
fn reconsider_big_nodes(
    structure: &StructureInfo,
    nodeid2pos: &HashMap<usize, usize>,
    results: &mut ResultInfoDeterminism,
    clustering_size: usize
) -> Vec<usize>{

    // TODO: only insert one for the equivalent ones
    println!("Reconsidering again searching big nodes");
    let mut to_study_again = Vec::new();
    for node_id in &results.unknown_nodes{
        let node_info = &structure.nodes[nodeid2pos[node_id]];
        let number_constraints = node_info.constraints.len();
        //println!("Studying node {} of {} constraints", node_id, number_constraints);
        if number_constraints > clustering_size {
            to_study_again.push(*node_id);
        }
    }

    // Remove from the studied nodes as we will consider again
    for node_id in &to_study_again{
        results.studied_nodes.remove(node_id);
        results.unknown_nodes.remove(node_id);
    }

    to_study_again
}


fn update_result_for_class(node_result: &PossibleResult, equiv_class: &Vec<usize>, results: &mut ResultInfoDeterminism){
	for node in equiv_class{
		results.studied_nodes.insert(*node, node_result.clone());
		match node_result{
			PossibleResult::VERIFIED =>{
				results.verified_nodes.insert(*node);
			},
			PossibleResult::FAILED =>{
				results.failed_nodes.insert(*node);
			},
			PossibleResult::UNKNOWN =>{
				results.unknown_nodes.insert(*node);
			},
			_ => unreachable!(),
		}	
	}
}

// Returns the total number of constraints and the total number of constraints in verified components
fn compute_info_constraints(
    results: &mut ResultInfoDeterminism, 
    structure: &StructureInfo,
    nodeid2pos: &HashMap<usize, usize>,
){
    let mut number_of_constraints = 0;
    let mut number_of_constraints_verified = 0;
    for (node_id, result) in &results.studied_nodes{
        let node_info = &structure.nodes[nodeid2pos[node_id]];
        number_of_constraints += node_info.constraints.len();
        if *result == PossibleResult::VERIFIED {
            number_of_constraints_verified += node_info.constraints.len();
        }
    }
    results.total_constraints = number_of_constraints;
    results.verified_constraints = number_of_constraints_verified;
}

fn compute_info_fails_original_template(
    results: &mut ResultInfoDeterminism, 
    structure: &StructureInfo,
    nodeid2pos: &HashMap<usize, usize>,
    original_structure: &BTreeMap<usize, String>
){
    let mut original_unverified_templates = HashSet::new();
    let mut number_unverified_orig_constraints = 0;
    let mut number_unverified_orig_constraints_noreps = 0;
    let mut unverified_nodes_to_templates = HashMap::new();
    let mut unverified_nodes_to_nodes = HashMap::new();


    let mut constraint_to_node = vec![0; results.total_constraints];
    for node in &structure.nodes{
        for c_index in &node.constraints{
            constraint_to_node[*c_index] = node.node_id;
        }
    }

    for node_id in &results.failed_nodes{
        let node_info = &structure.nodes[nodeid2pos[node_id]];
        let mut unverified_templates = HashSet::new();
        let mut unverified_nodes = HashSet::new();
        for c in &node_info.constraints{
            let (prev_c, component, mut last_c) = 
                get_constraint_info_component(original_structure, *c);
            if last_c == 0{
                last_c = results.total_constraints;
            }
            for c in prev_c..last_c{
                unverified_nodes.insert(constraint_to_node[c]);
            }
            //number_unverified_orig_constraints += last_c - prev_c;
            if !original_unverified_templates.contains(&component){
                number_unverified_orig_constraints_noreps += last_c - prev_c;
            }
            original_unverified_templates.insert(component.clone());
            unverified_templates.insert(component);
        }   
        unverified_nodes_to_templates.insert(*node_id, unverified_templates);
        unverified_nodes_to_nodes.insert(*node_id, unverified_nodes);

    }
    for node_id in &results.unknown_nodes{
        let node_info = &structure.nodes[nodeid2pos[node_id]];
        let mut unverified_templates = HashSet::new();
        let mut unverified_nodes = HashSet::new();
        for c in &node_info.constraints{
            let (prev_c, component, mut last_c) = 
                get_constraint_info_component(original_structure, *c);
            if last_c == 0{
                last_c = results.total_constraints;
            }
            for c in prev_c..last_c{
                unverified_nodes.insert(constraint_to_node[c]);
            }
            //number_unverified_orig_constraints += last_c - prev_c;
            if !original_unverified_templates.contains(&component){
                number_unverified_orig_constraints_noreps += last_c - prev_c;
            }
            original_unverified_templates.insert(component.clone());
            unverified_templates.insert(component);
        }   
        unverified_nodes_to_templates.insert(*node_id, unverified_templates);
        unverified_nodes_to_nodes.insert(*node_id, unverified_nodes);
    }

    for node_id in &results.unknown_undivisible_nodes{
        let node_info = &structure.nodes[nodeid2pos[node_id]];
        let mut unverified_templates = HashSet::new();
        let mut unverified_nodes = HashSet::new();
        for c in &node_info.constraints{
            let (prev_c, component, mut last_c) = 
                get_constraint_info_component(original_structure, *c);
            if last_c == 0{
                last_c = results.total_constraints;
            }
            for c in prev_c..last_c{
                unverified_nodes.insert(constraint_to_node[c]);
            }
            //number_unverified_orig_constraints += last_c - prev_c;
            if !original_unverified_templates.contains(&component){
                number_unverified_orig_constraints_noreps += last_c - prev_c;
            }
            original_unverified_templates.insert(component.clone());
            unverified_templates.insert(component);
        }   
        unverified_nodes_to_templates.insert(*node_id, unverified_templates);
        unverified_nodes_to_nodes.insert(*node_id, unverified_nodes);

    }

    //results.number_unverified_orig_constraints = Some(number_unverified_orig_constraints);
    results.number_unverified_orig_constraints_noreps = Some(number_unverified_orig_constraints_noreps);    
    results.fails_original_templates = Some(original_unverified_templates);
    results.unverified_nodes_to_templates = Some(unverified_nodes_to_templates); 
    results.unverified_nodes_to_nodes = Some(unverified_nodes_to_nodes); 

}

fn build_determinism_report(
    input: &crate::Input,
    results: &ResultInfoDeterminism,
    structure: &StructureInfo,
    nodeid2pos: &HashMap<usize, usize>,
) -> report::VerificationReport {
    let total_verified = results.verified_nodes.len() + results.previously_verified_nodes.len();
    let total_timeout  = results.unknown_nodes.len() + results.unknown_undivisible_nodes.len();

    let overall = report::compute_overall(
        results.failed_nodes.is_empty(),
        total_timeout == 0,
    );

    let verified_pct = if results.total_constraints > 0 {
        (results.verified_constraints as f64 / results.total_constraints as f64) * 100.0
    } else {
        0.0
    };

    let summary = report::ReportSummary {
        total_nodes: results.studied_nodes.len(),
        verified_nodes: total_verified,
        previously_verified_nodes: Some(results.previously_verified_nodes.len()),
        failed_nodes: results.failed_nodes.len(),
        timeout_nodes: total_timeout,
        total_constraints: Some(results.total_constraints),
        verified_constraints: Some(results.verified_constraints),
        verified_constraints_pct: Some(verified_pct),
    };

    let mut nodes: Vec<report::NodeResult> = results.studied_nodes.iter().map(|(node_id, result)| {
        let (node_name, num_constraints) = nodeid2pos.get(node_id)
            .and_then(|&pos| structure.nodes.get(pos))
            .map(|n| (n.node_name.clone(), n.constraints.len()))
            .unwrap_or_else(|| (String::new(), 0));
        report::NodeResult {
            node_id: *node_id,
            node_name,
            result: report::possible_result_str(result).to_string(),
            num_constraints: Some(num_constraints),
            previously_verified: Some(results.previously_verified_nodes.contains(node_id)),
        }
    }).collect();
    nodes.sort_by_key(|n| n.node_id);

    
    let names: std::collections::HashSet<String> = results.failed_nodes.iter()
            .chain(results.unknown_nodes.iter())
            .chain(results.unknown_undivisible_nodes.iter())
            .filter_map(|node_id| {
                nodeid2pos.get(node_id)
                    .and_then(|&pos| structure.nodes.get(pos))
                    .map(|n| n.node_name.clone())
            })
            .filter(|name| !name.is_empty())
            .collect();
    let failed_templates = if names.is_empty() {
            None
        } else {
            let mut v: Vec<String> = names.into_iter().collect();
            v.sort();
            Some(v)
        };

    report::VerificationReport {
        check_type: report::CheckType::Determinism,
        input_circuit: input.input_r1cs.display().to_string(),
        second_circuit: None,
        solver: report::solver_to_str(input.solver_option).to_string(),
        timeout_ms: input.timeout,
        overall_result: overall,
        summary,
        nodes,
        failed_templates,
    }
}


fn export_to_json_results(
    results: &ResultInfoDeterminism,
    file_name: &Path,
){
    let mut map_results = HashMap::new();
    for (node, value) in &results.studied_nodes{
        match value{
            PossibleResult::VERIFIED =>{
                map_results.insert(node, "verified");
            },
            PossibleResult::UNKNOWN =>{
                map_results.insert(node, "unknown");
            },
            PossibleResult::FAILED =>{
                map_results.insert(node, "failed");
            },
            PossibleResult::NOSTUDIED =>{
                map_results.insert(node, "verified");
            },
            PossibleResult::NOTHING =>{
                map_results.insert(node, "verified");
            }
        }
    }

    let file = File::create(file_name).unwrap();
    let writer = BufWriter::new(file);
    let _ = serde_json::to_writer_pretty(writer, &map_results);
}

fn print_pretty_results(
    results: &ResultInfoDeterminism,
    structure: &StructureInfo,
    node_id_to_pos: &HashMap<usize, usize>,
){

    println!();

    println!("--------------------------------------------");
    println!("--------------------------------------------");
    println!("------- AVAZAR VERIFICATION RESULTS --------");
    println!("--------------------------------------------");
    println!("--------------------------------------------\n");

    if results.failed_nodes.is_empty() && results.unknown_nodes.is_empty() && results.unknown_undivisible_nodes.is_empty(){
        println!("-> All nodes satisfy determinism :)");
    } else{
    	println!("-> AVAZAR could not verify determinism of all components");
    	if !results.failed_nodes.is_empty(){
        	println!("Nodes that do not satisfy determinism: ");
        	for c in &results.failed_nodes{
                let pos = node_id_to_pos.get(c).unwrap();
                let node_name = &structure.nodes[*pos].node_name;
    			println!("    - Node {}: {}, ", c,  node_name);    		}
        }
    	if !results.unknown_nodes.is_empty() || !results.unknown_undivisible_nodes.is_empty(){
        	println!("Nodes that timeout when checking determinism: ");
        	for c in &results.unknown_nodes{
                let pos = node_id_to_pos.get(c).unwrap();
                let node_name = &structure.nodes[*pos].node_name;
    			println!("    - Node {}: {}, ", c,  node_name);    
    		}
            for c in &results.unknown_undivisible_nodes{
                let pos = node_id_to_pos.get(c).unwrap();
                let node_name = &structure.nodes[*pos].node_name;
    			println!("    - Node {}: {}, ", c,  node_name);
    		}
        }
    }
    println!("  * Number of verified nodes (determinism): {}",  results.verified_nodes.len() + results.previously_verified_nodes.len());
    if results.previously_verified_nodes.len() > 0{
        println!("    - Number of nodes that were verified previously (syntactic analysis): {}", results.previously_verified_nodes.len());
    }
    if results.verified_nodes.len() > 0{
        println!("    - Number of nodes that were verified by AVAZAR tool: {}", results.verified_nodes.len());
    } 
    println!("  * Number of failed nodes (determinism): {}",  results.failed_nodes.len());        
    println!("  * Number of timeout nodes (determinism): {}",  results.unknown_nodes.len()+results.unknown_undivisible_nodes.len());
    println!("  * Percentage of constraints that are in verified nodes : {}%", (results.verified_constraints as f64 / results.total_constraints as f64) * 100.0);
    println!("\n\n\n");
    if results.fails_original_templates.is_some(){
        let original_fails = results.fails_original_templates.as_ref().unwrap();
        //let number_unverified_orig_constraints = results.number_unverified_orig_constraints.unwrap();
        let number_unverified_orig_constraints_noreps = results.number_unverified_orig_constraints_noreps.unwrap();
  
        if !original_fails.is_empty(){
            println!("The constraints that are not verified are in the following original components of the circuit: ");
            for c in original_fails{
                println!("    - {}, ", c);
            }
            //println!("The total number of constraints in these templates is: {} ({}%)", number_unverified_orig_constraints, (number_unverified_orig_constraints as f64 / results.total_constraints as f64) * 100.0);
            println!("The number of constraints in these templates is: {}", number_unverified_orig_constraints_noreps);
            println!("\n\n\n\n");

        }

        println!("******* INFO UNVERIFIED NODES *******");
        let failed_node_to_temp = results.unverified_nodes_to_templates.as_ref().unwrap();
        let failed_node_to_nodes = results.unverified_nodes_to_nodes.as_ref().unwrap();

        for (node_id, temps) in failed_node_to_temp{
            println!("- The node {} is not verified and has constraints of templates:", node_id);
            for t in temps{
                println!("   *{}", t);
            }
            let nodes = failed_node_to_nodes.get(node_id).unwrap();
            println!("- The constraints of these templates are in nodes:");
            for t in nodes{
                println!("   *{}", t);
            }
            println!("\n");

        }
        

    }


}
