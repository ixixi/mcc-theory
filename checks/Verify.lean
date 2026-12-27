module

import MCCTheory

-- MCCTheory.Circuit.Bounds
#check MCCTheory.Circuit.TwoStage.approximation
#print axioms MCCTheory.Circuit.TwoStage.approximation
#check MCCTheory.Circuit.TwoStage.shared_bound
#print axioms MCCTheory.Circuit.TwoStage.shared_bound

-- MCCTheory.Circuit.Certificates
#check MCCTheory.Tree.exists_certified_cover
#print axioms MCCTheory.Tree.exists_certified_cover
#check MCCTheory.Tree.Packed.subset
#print axioms MCCTheory.Tree.Packed.subset
#check MCCTheory.Tree.cover_of_tests
#print axioms MCCTheory.Tree.cover_of_tests
#check MCCTheory.Circuit.TwoStage.export_bound
#print axioms MCCTheory.Circuit.TwoStage.export_bound
#check MCCTheory.Circuit.TwoStage.centers
#print axioms MCCTheory.Circuit.TwoStage.centers

-- MCCTheory.Circuit.Characterization
#check MCCTheory.Circuit.twoStage_iff_centers
#print axioms MCCTheory.Circuit.twoStage_iff_centers
#check MCCTheory.Circuit.twoStage_iff_tests
#print axioms MCCTheory.Circuit.twoStage_iff_tests
#check MCCTheory.Circuit.simultaneous_minima
#print axioms MCCTheory.Circuit.simultaneous_minima
#check MCCTheory.Circuit.twoStage_iff_signed
#print axioms MCCTheory.Circuit.twoStage_iff_signed
#check MCCTheory.Circuit.nested_maxima
#print axioms MCCTheory.Circuit.nested_maxima

-- MCCTheory.Circuit.Construction
#check MCCTheory.Circuit.SignedRun.toRun
#print axioms MCCTheory.Circuit.SignedRun.toRun
#check MCCTheory.Circuit.SignedTwoStage.toTwoStage
#print axioms MCCTheory.Circuit.SignedTwoStage.toTwoStage
#check MCCTheory.Circuit.signedTwoStage_of_centers
#print axioms MCCTheory.Circuit.signedTwoStage_of_centers
#check MCCTheory.Circuit.twoStage_of_centers
#print axioms MCCTheory.Circuit.twoStage_of_centers

-- MCCTheory.Circuit.Dual
#check MCCTheory.Circuit.field_independent_dual
#print axioms MCCTheory.Circuit.field_independent_dual

-- MCCTheory.Circuit.Examples
#check MCCTheory.Circuit.Prefix.no_exports
#print axioms MCCTheory.Circuit.Prefix.no_exports
#check MCCTheory.Circuit.Prefix.scan
#print axioms MCCTheory.Circuit.Prefix.scan
#check MCCTheory.Circuit.Prefix.total_gates
#print axioms MCCTheory.Circuit.Prefix.total_gates
#check MCCTheory.Circuit.Prefix.size_first
#print axioms MCCTheory.Circuit.Prefix.size_first
#check MCCTheory.Circuit.Prefix.price_separation
#print axioms MCCTheory.Circuit.Prefix.price_separation

-- MCCTheory.Circuit.Machine
#check MCCTheory.Circuit.wire_mem_raw
#print axioms MCCTheory.Circuit.wire_mem_raw
#check MCCTheory.Circuit.zero_mem_raw
#print axioms MCCTheory.Circuit.zero_mem_raw
#check MCCTheory.Circuit.Run.subset
#print axioms MCCTheory.Circuit.Run.subset
#check MCCTheory.Circuit.Run.append
#print axioms MCCTheory.Circuit.Run.append

-- MCCTheory.Circuit.Numerical
#check MCCTheory.Circuit.Numerical.half_feasible
#print axioms MCCTheory.Circuit.Numerical.half_feasible
#check MCCTheory.Circuit.Numerical.half_error
#print axioms MCCTheory.Circuit.Numerical.half_error
#check MCCTheory.Circuit.Numerical.target_infeasible
#print axioms MCCTheory.Circuit.Numerical.target_infeasible
#check MCCTheory.Circuit.Numerical.binary_lower
#print axioms MCCTheory.Circuit.Numerical.binary_lower

-- MCCTheory.Circuit.Projection
#check MCCTheory.Circuit.mem_deleteColumns
#print axioms MCCTheory.Circuit.mem_deleteColumns
#check MCCTheory.Circuit.TwoStage.project
#print axioms MCCTheory.Circuit.TwoStage.project
#check MCCTheory.Circuit.TwoStage.extendZeros
#print axioms MCCTheory.Circuit.TwoStage.extendZeros
#check MCCTheory.Circuit.unshared
#print axioms MCCTheory.Circuit.unshared
#check MCCTheory.Circuit.TwoStage.restore
#print axioms MCCTheory.Circuit.TwoStage.restore

-- MCCTheory.Circuit.ProjectionCost
#check MCCTheory.Circuit.costs_attained
#print axioms MCCTheory.Circuit.costs_attained
#check MCCTheory.Circuit.deletion_cost_bounds
#print axioms MCCTheory.Circuit.deletion_cost_bounds

-- MCCTheory.Circuit.ProjectionSearch
#check MCCTheory.Circuit.laminar_iff_conflict_cover
#print axioms MCCTheory.Circuit.laminar_iff_conflict_cover
#check MCCTheory.Circuit.Deletion.search_spec
#print axioms MCCTheory.Circuit.Deletion.search_spec
#check MCCTheory.Circuit.Deletion.search_root
#print axioms MCCTheory.Circuit.Deletion.search_root
#check MCCTheory.Circuit.Deletion.crosses_iff
#print axioms MCCTheory.Circuit.Deletion.crosses_iff
#check MCCTheory.Circuit.Deletion.edgeList_spec
#print axioms MCCTheory.Circuit.Deletion.edgeList_spec
#check MCCTheory.Circuit.Deletion.matrix_search
#print axioms MCCTheory.Circuit.Deletion.matrix_search

-- MCCTheory.Circuit.Support
#check MCCTheory.Circuit.supp_linear
#print axioms MCCTheory.Circuit.supp_linear
#check MCCTheory.Circuit.Available.union_bound
#print axioms MCCTheory.Circuit.Available.union_bound
#check MCCTheory.Circuit.Available.single_bound
#print axioms MCCTheory.Circuit.Available.single_bound

-- MCCTheory.Evidence.Policy
#check MCCTheory.Evidence.policy_tail
#print axioms MCCTheory.Evidence.policy_tail
#check MCCTheory.Evidence.simultaneous_policies
#print axioms MCCTheory.Evidence.simultaneous_policies

-- MCCTheory.Grammar.Cells
#check MCCTheory.Grammar.mem_box
#print axioms MCCTheory.Grammar.mem_box
#check MCCTheory.Grammar.box_card
#print axioms MCCTheory.Grammar.box_card
#check MCCTheory.Grammar.best_subset
#print axioms MCCTheory.Grammar.best_subset
#check MCCTheory.Grammar.best_le
#print axioms MCCTheory.Grammar.best_le
#check MCCTheory.Grammar.best_card
#print axioms MCCTheory.Grammar.best_card
#check MCCTheory.Grammar.splits_card
#print axioms MCCTheory.Grammar.splits_card
#check MCCTheory.Grammar.cells_card
#print axioms MCCTheory.Grammar.cells_card
#check MCCTheory.Grammar.cells_sound
#print axioms MCCTheory.Grammar.cells_sound
#check MCCTheory.Grammar.cells_complete
#print axioms MCCTheory.Grammar.cells_complete
#check MCCTheory.Grammar.taskCost_isLeast
#print axioms MCCTheory.Grammar.taskCost_isLeast

-- MCCTheory.Grammar.Dag
#check MCCTheory.Grammar.Dag.eval_eq_cells
#print axioms MCCTheory.Grammar.Dag.eval_eq_cells
#check MCCTheory.Grammar.keys_card
#print axioms MCCTheory.Grammar.keys_card

-- MCCTheory.Grammar.Frontier
#check MCCTheory.Grammar.Frontier.solve_isLeast
#print axioms MCCTheory.Grammar.Frontier.solve_isLeast
#check MCCTheory.Grammar.Frontier.solve_eq_optimum
#print axioms MCCTheory.Grammar.Frontier.solve_eq_optimum
#check MCCTheory.Grammar.Frontier.interval_scope
#print axioms MCCTheory.Grammar.Frontier.interval_scope
#check MCCTheory.Grammar.Frontier.advance_live
#print axioms MCCTheory.Grammar.Frontier.advance_live
#check MCCTheory.Grammar.Frontier.transition_key
#print axioms MCCTheory.Grammar.Frontier.transition_key
#check MCCTheory.Grammar.Frontier.keys_card_le
#print axioms MCCTheory.Grammar.Frontier.keys_card_le
#check MCCTheory.Grammar.Frontier.transitions_card_le
#print axioms MCCTheory.Grammar.Frontier.transitions_card_le

-- MCCTheory.Grammar.Joint
#check MCCTheory.Grammar.local_sum_isLeast
#print axioms MCCTheory.Grammar.local_sum_isLeast
#check MCCTheory.Grammar.joint_isLeast
#print axioms MCCTheory.Grammar.joint_isLeast

-- MCCTheory.Grammar.Parser
#check MCCTheory.Grammar.run_append_iff
#print axioms MCCTheory.Grammar.run_append_iff
#check MCCTheory.Grammar.run_one_iff
#print axioms MCCTheory.Grammar.run_one_iff
#check MCCTheory.Grammar.run_iff_spell
#print axioms MCCTheory.Grammar.run_iff_spell
#check MCCTheory.Grammar.states_card
#print axioms MCCTheory.Grammar.states_card
#check MCCTheory.Grammar.Step.closed
#print axioms MCCTheory.Grammar.Step.closed
#check MCCTheory.Grammar.Run.closed
#print axioms MCCTheory.Grammar.Run.closed

-- MCCTheory.Reuse.Batch
#check MCCTheory.Reuse.batch_containment_bound
#print axioms MCCTheory.Reuse.batch_containment_bound

-- MCCTheory.Reuse.Coverage
#check MCCTheory.Reuse.corpus_saving_bounds
#print axioms MCCTheory.Reuse.corpus_saving_bounds
#check MCCTheory.Reuse.greedy_coverage_bound
#print axioms MCCTheory.Reuse.greedy_coverage_bound
#check MCCTheory.Reuse.greedy_saving_bound
#print axioms MCCTheory.Reuse.greedy_saving_bound

-- MCCTheory.Reuse.Greedy
#check MCCTheory.Reuse.exists_greedy_run
#print axioms MCCTheory.Reuse.exists_greedy_run
#check MCCTheory.Reuse.greedy_step_gain
#print axioms MCCTheory.Reuse.greedy_step_gain
#check MCCTheory.Reuse.exists_greedy_selection
#print axioms MCCTheory.Reuse.exists_greedy_selection
#check MCCTheory.Reuse.batch_greedy_guarantee
#print axioms MCCTheory.Reuse.batch_greedy_guarantee

-- MCCTheory.Reuse.Intervals
#check MCCTheory.Reuse.two_packing_cover
#print axioms MCCTheory.Reuse.two_packing_cover
#check MCCTheory.Reuse.interval_saving_bounds
#print axioms MCCTheory.Reuse.interval_saving_bounds
#check MCCTheory.Reuse.interval_saving_sharp
#print axioms MCCTheory.Reuse.interval_saving_sharp

-- MCCTheory.Reuse.Intro
#check MCCTheory.Reuse.Intro.prefix_outputs
#print axioms MCCTheory.Reuse.Intro.prefix_outputs
#check MCCTheory.Reuse.Intro.trace_check
#print axioms MCCTheory.Reuse.Intro.trace_check
#check MCCTheory.Reuse.Intro.optimal_costs
#print axioms MCCTheory.Reuse.Intro.optimal_costs

-- MCCTheory.Reuse.Remainder
#check MCCTheory.Reuse.batch_greedy_remainder
#print axioms MCCTheory.Reuse.batch_greedy_remainder

-- MCCTheory.Reuse.Switching
#check MCCTheory.Reuse.tagged_pairs
#print axioms MCCTheory.Reuse.tagged_pairs
#check MCCTheory.Reuse.switching_universal
#print axioms MCCTheory.Reuse.switching_universal
#check MCCTheory.Reuse.switching_conjunction
#print axioms MCCTheory.Reuse.switching_conjunction

-- MCCTheory.Reuse.Tight
#check MCCTheory.Reuse.batch_greedy_tight
#print axioms MCCTheory.Reuse.batch_greedy_tight
#check MCCTheory.Reuse.batch_greedy_remainder_tight
#print axioms MCCTheory.Reuse.batch_greedy_remainder_tight

-- MCCTheory.Reuse.TightMenus
#check MCCTheory.Reuse.batch_greedy_tight_menus
#print axioms MCCTheory.Reuse.batch_greedy_tight_menus
#check MCCTheory.Reuse.batch_greedy_remainder_tight_menus
#print axioms MCCTheory.Reuse.batch_greedy_remainder_tight_menus

-- MCCTheory.Reuse.Witness
#check MCCTheory.Reuse.exists_witness
#print axioms MCCTheory.Reuse.exists_witness
#check MCCTheory.Reuse.witness_bound_iff
#print axioms MCCTheory.Reuse.witness_bound_iff

-- MCCTheory.Tree.Basic
#check MCCTheory.Tree.Rooted.vertex_induction
#print axioms MCCTheory.Tree.Rooted.vertex_induction

-- MCCTheory.Tree.Centers
#check MCCTheory.Tree.errors_incidence
#print axioms MCCTheory.Tree.errors_incidence
#check MCCTheory.Tree.packed_centers
#print axioms MCCTheory.Tree.packed_centers
#check MCCTheory.Tree.centers_of_approx
#print axioms MCCTheory.Tree.centers_of_approx

-- MCCTheory.Tree.Cut
#check MCCTheory.Tree.exists_crossing_of_cut_ne_zero
#print axioms MCCTheory.Tree.exists_crossing_of_cut_ne_zero

-- MCCTheory.Tree.DP
#check MCCTheory.Tree.DP.Branch.top_mem
#print axioms MCCTheory.Tree.DP.Branch.top_mem
#check MCCTheory.Tree.DP.Model.prune_subset
#print axioms MCCTheory.Tree.DP.Model.prune_subset
#check MCCTheory.Tree.DP.Model.prune_unique
#print axioms MCCTheory.Tree.DP.Model.prune_unique
#check MCCTheory.Tree.DP.Model.table_sound
#print axioms MCCTheory.Tree.DP.Model.table_sound
#check MCCTheory.Tree.DP.Model.table_unique
#print axioms MCCTheory.Tree.DP.Model.table_unique
#check MCCTheory.Tree.DP.Model.table_complete
#print axioms MCCTheory.Tree.DP.Model.table_complete
#check MCCTheory.Tree.DP.Model.table_exact
#print axioms MCCTheory.Tree.DP.Model.table_exact
#check MCCTheory.Tree.DP.Model.root_min
#print axioms MCCTheory.Tree.DP.Model.root_min

-- MCCTheory.Tree.DPBounds
#check MCCTheory.Tree.DP.Model.Run.bounds
#print axioms MCCTheory.Tree.DP.Model.Run.bounds
#check MCCTheory.Tree.DP.Model.table_card
#print axioms MCCTheory.Tree.DP.Model.table_card
#check MCCTheory.Tree.DP.Model.pairs_le
#print axioms MCCTheory.Tree.DP.Model.pairs_le
#check MCCTheory.Tree.DP.Model.pairCount_le
#print axioms MCCTheory.Tree.DP.Model.pairCount_le

-- MCCTheory.Tree.DPCorrect
#check MCCTheory.Tree.DP.root_sound
#print axioms MCCTheory.Tree.DP.root_sound
#check MCCTheory.Tree.DP.root_complete
#print axioms MCCTheory.Tree.DP.root_complete
#check MCCTheory.Tree.DP.optimal_root
#print axioms MCCTheory.Tree.DP.optimal_root

-- MCCTheory.Tree.DPCost
#check MCCTheory.Tree.DP.Represents.eval_cost
#print axioms MCCTheory.Tree.DP.Represents.eval_cost

-- MCCTheory.Tree.DPLocal
#check MCCTheory.Tree.DP.Branch.edge_nodes
#print axioms MCCTheory.Tree.DP.Branch.edge_nodes
#check MCCTheory.Tree.DP.Branch.linked.left
#print axioms MCCTheory.Tree.DP.Branch.linked.left
#check MCCTheory.Tree.DP.Model.eval_label
#print axioms MCCTheory.Tree.DP.Model.eval_label
#check MCCTheory.Tree.DP.Model.eval_ready
#print axioms MCCTheory.Tree.DP.Model.eval_ready
#check MCCTheory.Tree.DP.Model.run_iff
#print axioms MCCTheory.Tree.DP.Model.run_iff

-- MCCTheory.Tree.DPOffers
#check MCCTheory.Tree.DP.reference_local
#print axioms MCCTheory.Tree.DP.reference_local
#check MCCTheory.Tree.DP.reference_card
#print axioms MCCTheory.Tree.DP.reference_card

-- MCCTheory.Tree.DPShape
#check MCCTheory.Tree.DP.exists_representation
#print axioms MCCTheory.Tree.DP.exists_representation
#check MCCTheory.Tree.DP.Represents.linked
#print axioms MCCTheory.Tree.DP.Represents.linked
#check MCCTheory.Tree.DP.Represents.run_root_iff
#print axioms MCCTheory.Tree.DP.Represents.run_root_iff

-- MCCTheory.Tree.Distance
#check MCCTheory.Tree.gap_eq_zero_iff
#print axioms MCCTheory.Tree.gap_eq_zero_iff
#check MCCTheory.Tree.Rooted.Adjacent.symm
#print axioms MCCTheory.Tree.Rooted.Adjacent.symm
#check MCCTheory.Tree.Rooted.Adjacent.right
#print axioms MCCTheory.Tree.Rooted.Adjacent.right
#check MCCTheory.Tree.Rooted.Adjacent.gap_one
#print axioms MCCTheory.Tree.Rooted.Adjacent.gap_one
#check MCCTheory.Tree.Rooted.adjacent_closer
#print axioms MCCTheory.Tree.Rooted.adjacent_closer
#check MCCTheory.Tree.Rooted.Labels.le_add_gap
#print axioms MCCTheory.Tree.Rooted.Labels.le_add_gap
#check MCCTheory.Tree.Rooted.labels_nearestGap
#print axioms MCCTheory.Tree.Rooted.labels_nearestGap
#check MCCTheory.Tree.Rooted.Labels.le_depth
#print axioms MCCTheory.Tree.Rooted.Labels.le_depth
#check MCCTheory.Tree.Rooted.mem_zeroCenters
#print axioms MCCTheory.Tree.Rooted.mem_zeroCenters
#check MCCTheory.Tree.Rooted.zeroCenters_valid
#print axioms MCCTheory.Tree.Rooted.zeroCenters_valid
#check MCCTheory.Tree.Rooted.zeroCenters_nearestGap
#print axioms MCCTheory.Tree.Rooted.zeroCenters_nearestGap
#check MCCTheory.Tree.Rooted.Labels.eq_nearestGap
#print axioms MCCTheory.Tree.Rooted.Labels.eq_nearestGap
#check MCCTheory.Tree.Rooted.labels_iff_distance
#print axioms MCCTheory.Tree.Rooted.labels_iff_distance

-- MCCTheory.Tree.Metric
#check MCCTheory.Tree.gap_comm
#print axioms MCCTheory.Tree.gap_comm
#check MCCTheory.Tree.gap_triangle
#print axioms MCCTheory.Tree.gap_triangle
#check MCCTheory.Tree.gap_empty
#print axioms MCCTheory.Tree.gap_empty
#check MCCTheory.Tree.gap_self
#print axioms MCCTheory.Tree.gap_self
#check MCCTheory.Tree.gap_of_subset
#print axioms MCCTheory.Tree.gap_of_subset
#check MCCTheory.Tree.gap_tip
#print axioms MCCTheory.Tree.gap_tip

-- MCCTheory.Tree.Optimization
#check MCCTheory.Tree.mem_shared_iff
#print axioms MCCTheory.Tree.mem_shared_iff
#check MCCTheory.Tree.Rooted.Labels.covers_iff
#print axioms MCCTheory.Tree.Rooted.Labels.covers_iff
#check MCCTheory.Tree.budgetCost_mono
#print axioms MCCTheory.Tree.budgetCost_mono
#check MCCTheory.Tree.optimal_labels
#print axioms MCCTheory.Tree.optimal_labels
#check MCCTheory.Tree.tree_circuit_min
#print axioms MCCTheory.Tree.tree_circuit_min

-- MCCTheory.Tree.Paths
#check MCCTheory.Tree.Rooted.tip_subset
#print axioms MCCTheory.Tree.Rooted.tip_subset
#check MCCTheory.Tree.Rooted.strict_prefix
#print axioms MCCTheory.Tree.Rooted.strict_prefix
#check MCCTheory.Tree.Rooted.comparable
#print axioms MCCTheory.Tree.Rooted.comparable
#check MCCTheory.Tree.Rooted.prefix_of_card
#print axioms MCCTheory.Tree.Rooted.prefix_of_card
#check MCCTheory.Tree.Rooted.below
#print axioms MCCTheory.Tree.Rooted.below
#check MCCTheory.Tree.Rooted.top_hits
#print axioms MCCTheory.Tree.Rooted.top_hits

-- MCCTheory.Tree.Piercing
#check MCCTheory.Tree.select_tops
#print axioms MCCTheory.Tree.select_tops
#check MCCTheory.Tree.representative_rows
#print axioms MCCTheory.Tree.representative_rows

-- MCCTheory.Tree.Rank
#check MCCTheory.Tree.nearestGap_le
#print axioms MCCTheory.Tree.nearestGap_le
#check MCCTheory.Tree.nearestGap_attained
#print axioms MCCTheory.Tree.nearestGap_attained
#check MCCTheory.Tree.copy_nearest
#print axioms MCCTheory.Tree.copy_nearest
#check MCCTheory.Tree.rank_approx_iff
#print axioms MCCTheory.Tree.rank_approx_iff
#check MCCTheory.Tree.rank_weighted_min
#print axioms MCCTheory.Tree.rank_weighted_min

-- MCCTheory.Tree.Recognition
#check MCCTheory.Tree.laminar_of_rooted
#print axioms MCCTheory.Tree.laminar_of_rooted
#check MCCTheory.Tree.Laminar.exists_rooted
#print axioms MCCTheory.Tree.Laminar.exists_rooted
#check MCCTheory.Tree.laminar_iff_rooted
#print axioms MCCTheory.Tree.laminar_iff_rooted

-- MCCTheory.Tree.Separation
#check MCCTheory.Tree.cut_path
#print axioms MCCTheory.Tree.cut_path
#check MCCTheory.Tree.support_strict
#print axioms MCCTheory.Tree.support_strict
#check MCCTheory.Tree.separated_independent
#print axioms MCCTheory.Tree.separated_independent
#check MCCTheory.Tree.disjoint_balls_independent
#print axioms MCCTheory.Tree.disjoint_balls_independent
