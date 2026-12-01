import Rule110ImageInvariant
import Rule110ConeSharpness
import Rule110CyclePeriod
import Rule110ForbiddenWordLink
import Rule110CyclicPredecessor
import Rule110TraceFibre
import Rule110CoupledState

#check @Rule110GlobalDynamics.evolve_no_orphan_01010
#check @Rule110GlobalDynamics.iterRow_no_orphan_01010
#check @Rule110GlobalDynamics.imageTail_step_eq_evolve
#check @Rule110GlobalDynamics.phase_step
#check @Rule110GlobalDynamics.phase_two
#check @Rule110GlobalDynamics.phase_three
#check @Rule110GlobalDynamics.wave_two
#check @Rule110GlobalDynamics.wave_three
#check @Rule110GlobalDynamics.singleOne_far_left
#check @Rule110GlobalDynamics.singleOne_boundary
#check @Rule110GlobalDynamics.reduced_endpoint_influential
#check @Rule110GlobalDynamics.cannot_reduce_left_input_radius
#check @Rule110GlobalDynamics.ordinary_endpoint_influential
#check @Rule110GlobalDynamics.cannot_reduce_right_input_radius
#check @Rule110GlobalDynamics.sharp_asymmetric_cone
#check @Rule110GlobalDynamics.ring_wave_three
#check @Rule110GlobalDynamics.no_wave_translation_at_least_two
#check @Rule110GlobalDynamics.ring_initial_two
#check @Rule110GlobalDynamics.ring_wave_blocks
#check @Rule110GlobalDynamics.ring_wave_at_mod_three
#check @Rule110GlobalDynamics.shift_256_ringWave
#check @Rule110GlobalDynamics.ring_wave_384
#check @Rule110GlobalDynamics.ring_wave_no_short_return
#check @Rule110GlobalDynamics.ring_initial_386
#check @Rule110GlobalDynamics.ringInitial_exact_cycle
#check @Rule110GlobalDynamics.lift256_ringInitialRow
#check @Rule110GlobalDynamics.ringInitialRow_exact_cycle
#check @Rule110Predecessor.no_path_010k10
#check @Rule110Predecessor.stepRow_ne_010k10
#check @Rule110Predecessor.stepRow_window_ne_010k10
#check @Rule110Predecessor.iterRow_window_ne_010k10
#check @existing_evolve_no_orphan_01010
#check @R110.exists_stepRow_iff_closedPath
#check @R110.traceNat_pos_iff
#check @R110.traceNat_eq_closed
#check @R110.traceNat_eq_fibre
#check @R110.traceNat_eq_fibre_length
#check @R110.svals_length_eq_fibre_part
#check @R110.walkOf_rowOf
#check @R110.rowOf_walkOf
#check @R110.sum_stepRow_weight
#check @R110.pushforward_weighted_trace
#check @R110.sum_fibre_length
#check @CoupledState.nextPairs_pairsOf
#check @CoupledState.second_nextPairs
#check @CoupledState.pairsOf_snd_injective
#check @CoupledState.label_pairsOf

#print axioms Rule110GlobalDynamics.evolve_no_orphan_01010
#print axioms Rule110GlobalDynamics.iterRow_no_orphan_01010
#print axioms Rule110GlobalDynamics.imageTail_step_eq_evolve
#print axioms Rule110GlobalDynamics.phase_step
#print axioms Rule110GlobalDynamics.phase_two
#print axioms Rule110GlobalDynamics.phase_three
#print axioms Rule110GlobalDynamics.wave_two
#print axioms Rule110GlobalDynamics.wave_three
#print axioms Rule110GlobalDynamics.singleOne_far_left
#print axioms Rule110GlobalDynamics.singleOne_boundary
#print axioms Rule110GlobalDynamics.reduced_endpoint_influential
#print axioms Rule110GlobalDynamics.cannot_reduce_left_input_radius
#print axioms Rule110GlobalDynamics.ordinary_endpoint_influential
#print axioms Rule110GlobalDynamics.cannot_reduce_right_input_radius
#print axioms Rule110GlobalDynamics.sharp_asymmetric_cone
#print axioms Rule110GlobalDynamics.ring_wave_three
#print axioms Rule110GlobalDynamics.no_wave_translation_at_least_two
#print axioms Rule110GlobalDynamics.ring_initial_two
#print axioms Rule110GlobalDynamics.ring_wave_blocks
#print axioms Rule110GlobalDynamics.ring_wave_at_mod_three
#print axioms Rule110GlobalDynamics.shift_256_ringWave
#print axioms Rule110GlobalDynamics.ring_wave_384
#print axioms Rule110GlobalDynamics.ring_wave_no_short_return
#print axioms Rule110GlobalDynamics.ring_initial_386
#print axioms Rule110GlobalDynamics.ringInitial_exact_cycle
#print axioms Rule110GlobalDynamics.lift256_ringInitialRow
#print axioms Rule110GlobalDynamics.ringInitialRow_exact_cycle
#print axioms Rule110Predecessor.no_path_010k10
#print axioms Rule110Predecessor.stepRow_ne_010k10
#print axioms Rule110Predecessor.stepRow_window_ne_010k10
#print axioms Rule110Predecessor.iterRow_window_ne_010k10
#print axioms existing_evolve_no_orphan_01010
#print axioms R110.exists_stepRow_iff_closedPath
#print axioms R110.traceNat_pos_iff
#print axioms R110.traceNat_eq_closed
#print axioms R110.traceNat_eq_fibre
#print axioms R110.traceNat_eq_fibre_length
#print axioms R110.svals_length_eq_fibre_part
#print axioms R110.walkOf_rowOf
#print axioms R110.rowOf_walkOf
#print axioms R110.sum_stepRow_weight
#print axioms R110.pushforward_weighted_trace
#print axioms R110.sum_fibre_length
#print axioms CoupledState.nextPairs_pairsOf
#print axioms CoupledState.second_nextPairs
#print axioms CoupledState.pairsOf_snd_injective
#print axioms CoupledState.label_pairsOf
