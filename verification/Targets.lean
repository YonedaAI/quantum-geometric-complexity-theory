import QGCT

/-! Print both goals, their actual proof obligations and their axiom dependencies.
All the statements are in the library imported by QGCT. -/

namespace YonedaAI

#print UniformGoal
#print StrongerGoal
#print MissingPriceBound
#check uniform_contract
#check nonuniform_contract
#check sufficient
#check sound
#check all_detectors_iff
#check uniform_detector
#check detector_price
#print axioms all_detectors_iff
#print axioms uniform_detector
#print axioms detector_price
#print axioms uniform_contract
#print axioms nonuniform_contract
#print axioms sufficient
#print axioms sound

end YonedaAI

namespace QGCT.Centered

#print Gap
#check exact_circuits
#check transfer
#check sufficient
#print axioms exact_circuits
#print axioms transfer
#print axioms sufficient

end QGCT.Centered

namespace QGCT.Centered

#print ProbeGap
#print Outruns
#check program_exact
#check probe_singleton
#check probe_transfer
#print axioms program_exact
#print axioms probe_transfer

end QGCT.Centered

namespace QGCT.Routing

#print Obstruction
#check arithmetic_minimum
#check polynomial_marks
#check transfer
#check sufficient
#print axioms arithmetic_minimum
#print axioms polynomial_marks
#print axioms transfer
#print axioms sufficient

end QGCT.Routing

namespace QGCT.Return

#print Outcomes
#print Wins
#check rank_identity
#check measurements
#check wins
#check unified
#check price_transfer
#print axioms rank_identity
#print axioms wins
#print axioms unified
#print axioms price_transfer

end QGCT.Return

namespace QGCT.Prefix

#print target
#print sat
#print Fits
#print chance
#print machineFirst
#print lengthFirst
#check compact
#check simultaneous
#check sat_language
#check fixed_limit
#check fixed_test
#check fixed_price
#check circuit_sat
#print axioms fixed_limit
#print axioms fixed_test
#print axioms fixed_price
#print axioms circuit_sat

end QGCT.Prefix

namespace QGCT.Prefix

#print concrete
#print Accurate
#print Expensive
#print matchesPlace
#print grid
#print cutoff
#print seen
#check grid_rank
#check sat_rank
#print axioms sat_rank
#check approximate_rank
#check networks
#check odd_test
#check cofinite_test
#check euler_rank
#check euler_cost
#print axioms networks
#print axioms odd_test
#print axioms cofinite_test
#print axioms euler_rank
#print axioms euler_cost

end QGCT.Prefix

namespace QGCT.Interference

#print rotate
#print shift
#print post
#print trials
#print hit
#check walk_iff
#check post_bound
#check hit_valid
#print axioms walk_iff
#print axioms post_bound
#print axioms hit_valid

end QGCT.Interference

namespace QGCT.Prefix

#print reading
#print photo
#print PhysicalCost
#print QGCT.Factorization.Budget
#print HighEnergy
#check single
#check local_light
#check physical
#check grid_budget
#check square_rank
#check hilbert_sat
#print axioms single
#print axioms local_light
#print axioms physical
#print axioms square_rank
#print axioms hilbert_sat

end QGCT.Prefix

-- The independent challenge restates these with no project definitions.
#check YonedaAI.sat_transfer
#print axioms YonedaAI.sat_transfer
#check YonedaAI.finite_catalog
#print axioms YonedaAI.finite_catalog
#check YonedaAI.finite_rank
#print axioms YonedaAI.finite_rank
#check YonedaAI.witness_packing
#print axioms YonedaAI.witness_packing
#check YonedaAI.three_swaps
#print axioms YonedaAI.three_swaps
#check YonedaAI.circuit_lower
#print axioms YonedaAI.circuit_lower
#check YonedaAI.extended_catalog
#print axioms YonedaAI.extended_catalog
#check YonedaAI.fourth_rank
#print axioms YonedaAI.fourth_rank
#check YonedaAI.circuit_ratio
#print axioms YonedaAI.circuit_ratio
#check QGCT.Transit.Reader.ceiling
#check QGCT.Transit.Reader.limit
#check QGCT.Fourth.through_four
#check QGCT.Fourth.lower
#check QGCT.Consistency.Signals.one_bit

namespace QGCT.Deletion

#print Split
#print Detects
#print Valid
#print Fails
#print Avoids
#print conflict
#check first_conflicts
#check executable
#check fixed_lengths
#check accepts_correct
#print axioms first_conflicts
#print axioms executable
#print axioms fixed_lengths
#print axioms accepts_correct

end QGCT.Deletion

namespace QGCT.Relay
#print Cloud
#print Accurate
#print Assisted
#print QGCT.Sight.Process
#check Cloud.energy
#check equality_iff
#check separation_iff
#print axioms Cloud.energy
#print axioms equality_iff
#print axioms separation_iff
end QGCT.Relay

namespace QGCT
#print Holography.Encodes
#print Holography.Recovers
#print Holography.cut
#print Holography.profile
#check Holography.recovery_iff
#check Holography.Encodes.split_price
#print Joint.replies
#print Joint.width
#print Joint.atPlace
#print Joint.HasIdentity
#print Joint.prices
#check Joint.transfer
#print Resilience.experiment
#print Resilience.budget
#print Resilience.demand
#print Joint.samples
#print Joint.costs
#print Joint.Diverges
#print Joint.Visible
#check Joint.robust
#check Joint.sharp
#check Joint.cheap
#check Joint.compressed
#print axioms Holography.recovery_iff
#print axioms Joint.transfer
#print axioms Joint.sharp
#print axioms Joint.compressed
end QGCT

namespace QGCT
#print Triples.At
#print Triples.Window
#print Triples.Match
#check Triples.three_sites
#check Triples.minimal
#print Triples.Robust
#check Triples.transfer
#check Anchors.stable
#print Joint.Pressure
#print axioms Triples.three_sites
#print axioms Triples.minimal
#print axioms Triples.transfer
#print axioms Anchors.stable
end QGCT

namespace QGCT
#print Swap.response
#print Swap.Cost
#print Swap.Pattern
#print Swap.collisions
#check Swap.sat_order
#check Swap.sharp
#check Swap.sat_degree
#check Swap.necessary_queries
#check Swap.optimal_transfer
#check Consistency.Fragment.sat_gates
#check Quantum.SatAdvice.sat_advice
#print axioms Swap.sat_order
#print axioms Swap.sharp
#print axioms Swap.sat_degree
#print axioms Swap.necessary_queries
#print axioms Swap.optimal_transfer
#print axioms Consistency.Fragment.sat_gates
#print axioms Quantum.SatAdvice.sat_advice
end QGCT

namespace QGCT
#print Walsh.test
#print Walsh.signs
#print Walsh.loss
#print Walsh.credit
#print Walsh.possible
#print Walsh.Scarce
#print Walsh.sameAt
#print Walsh.Report
#check Walsh.priced
#check Walsh.rank_price
#check Walsh.minimum
#check YonedaAI.walsh_minimum
#check YonedaAI.circuit_rate
#print axioms Walsh.priced
#print axioms Walsh.rank_price
#print axioms Walsh.minimum
#print axioms YonedaAI.walsh_minimum
#print axioms YonedaAI.circuit_rate
end QGCT

namespace QGCT
#print Frames.Flat
#print Frames.Balanced
#print Factorization.Fits
#check Factorization.compress
#check Factorization.joint_iff
#check Frames.criterion
#check Frames.positive_gap
#check YonedaAI.euclidean_compression
#check YonedaAI.real_walsh_frontier
#print axioms Factorization.compress
#print axioms Factorization.joint_iff
#print axioms Frames.criterion
#print axioms Frames.positive_gap
#print axioms YonedaAI.euclidean_compression
#print axioms YonedaAI.real_walsh_frontier
end QGCT

namespace QGCT
#print WalshComplex.Budget
#print WalshComplex.distSq
#check WalshComplex.minimum
#check WalshComplex.strict_advantage
#check YonedaAI.complex_walsh_minimum
#print axioms WalshComplex.minimum
#print axioms WalshComplex.strict_advantage
#print axioms YonedaAI.complex_walsh_minimum
end QGCT

#print QGCT.Consistency.Duplicate.Active
#print QGCT.Consistency.Duplicate.layer
#print QGCT.Consistency.Duplicate.Burst
#check QGCT.Consistency.Duplicate.burst_iff
#check QGCT.Consistency.Duplicate.Burst.windows
#check QGCT.Consistency.Duplicate.eventual_iff
#check YonedaAI.deletion_bursts
#print axioms QGCT.Consistency.Duplicate.burst_iff
#print axioms QGCT.Consistency.Duplicate.Burst.windows
#print axioms QGCT.Consistency.Duplicate.eventual_iff
#print axioms YonedaAI.deletion_bursts

#check YonedaAI.walsh_penalty
#print axioms YonedaAI.walsh_penalty
#check YonedaAI.support_count
#print axioms YonedaAI.support_count
#check QGCT.WalshGap.advantage
#print axioms QGCT.WalshGap.advantage
#check QGCT.Quantum.SatEntropy.small_errors
#print axioms QGCT.Quantum.SatEntropy.small_errors

#check QGCT.Quantum.SatEntropy.split_budget_iff
#print axioms QGCT.Quantum.SatEntropy.split_budget_iff
#check YonedaAI.unit_support_density
#print axioms YonedaAI.unit_support_density
#check YonedaAI.name_overhead
#print axioms YonedaAI.name_overhead
#check YonedaAI.support_growth
#print axioms YonedaAI.support_growth
#check YonedaAI.error_growth
#print axioms YonedaAI.error_growth
#check YonedaAI.error_profile
#print axioms YonedaAI.error_profile
#check YonedaAI.parity_price
#print axioms YonedaAI.parity_price
#check YonedaAI.typical_boundary
#print axioms YonedaAI.typical_boundary
