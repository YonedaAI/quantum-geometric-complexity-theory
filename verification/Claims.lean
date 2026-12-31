import QGCT

/-! Key statements in the paper, compiled against the public root of the library.
Use `cd lean && lake env lean ../verification/Claims.lean` to inspect them. -/

-- Shared circuit prices and limits
#check QGCT.greatest_price
#print axioms QGCT.greatest_price
#check QGCT.optimalPrice_singleton
#print axioms QGCT.optimalPrice_singleton
#check QGCT.Balance.near_sqrt
#print axioms QGCT.Balance.near_sqrt
#check QGCT.Balance.calibrated_near_sqrt
#print axioms QGCT.Balance.calibrated_near_sqrt
#check QGCT.Batch.price_eq_infimum
#print axioms QGCT.Batch.price_eq_infimum
#check QGCT.Batch.exact_certificate
#print axioms QGCT.Batch.exact_certificate
#check QGCT.Batch.polynomial_iff_simulation
#print axioms QGCT.Batch.polynomial_iff_simulation
#check QGCT.Entropy.universal
#print axioms QGCT.Entropy.universal
#check QGCT.Entropy.obstruction
#print axioms QGCT.Entropy.obstruction
#check QGCT.Coverage.Legal.ceiling
#print axioms QGCT.Coverage.Legal.ceiling
#check QGCT.Contextual.measurement_separation
#print axioms QGCT.Contextual.measurement_separation

-- Intersection defects
#check QGCT.Intersection.universal_iff
#print axioms QGCT.Intersection.universal_iff
#check QGCT.Intersection.scaled_price_iff
#print axioms QGCT.Intersection.scaled_price_iff
#check QGCT.Intersection.triple_trace
#print axioms QGCT.Intersection.triple_trace
#check QGCT.Intersection.finite_rate
#print axioms QGCT.Intersection.finite_rate
#check QGCT.Intersection.sunflower
#print axioms QGCT.Intersection.sunflower
#check QGCT.Intersection.Petals.star_iff
#print axioms QGCT.Intersection.Petals.star_iff

-- Verifier semantics, transmission, and orbit closure
#check QGCT.Description.mem_NP_iff
#print axioms QGCT.Description.mem_NP_iff
#check QGCT.Description.structural_transfer
#print axioms QGCT.Description.structural_transfer
#check QGCT.Description.uniform_target
#print axioms QGCT.Description.uniform_target
#check QGCT.Description.nonuniform_target
#print axioms QGCT.Description.nonuniform_target
#check QGCT.Phase.price_eq
#print axioms QGCT.Phase.price_eq
#check QGCT.TensorPricing.optimal_networkPrice
#print axioms QGCT.TensorPricing.optimal_networkPrice
#check QGCT.TensorPricing.optimal_wholeNetworkPrice
#print axioms QGCT.TensorPricing.optimal_wholeNetworkPrice
#check QGCT.TensorPricing.optimal_binaryNetworkPrice
#print axioms QGCT.TensorPricing.optimal_binaryNetworkPrice
#check QGCT.GeometricComplexity.Orbit.pointed_outside
#print axioms QGCT.GeometricComplexity.Orbit.pointed_outside
#check QGCT.GeometricComplexity.Orbit.least_degree
#print axioms QGCT.GeometricComplexity.Orbit.least_degree

-- Finite Galois theory and sample bounds
#check QGCT.Langlands.CosetSection.induce_character
#print axioms QGCT.Langlands.CosetSection.induce_character
#check QGCT.Langlands.Arithmetic.affine_matrix_hasProd
#print axioms QGCT.Langlands.Arithmetic.affine_matrix_hasProd
#check QGCT.Langlands.Arithmetic.affineL_recognition_iff
#print axioms QGCT.Langlands.Arithmetic.affineL_recognition_iff
#check QGCT.Langlands.Arithmetic.euler_recognition_iff
#print axioms QGCT.Langlands.Arithmetic.euler_recognition_iff
#check QGCT.Window.joint_criterion
#print axioms QGCT.Window.joint_criterion
#check QGCT.Window.quarter_iff
#print axioms QGCT.Window.quarter_iff
#check QGCT.Agreement.stable_scale
#print axioms QGCT.Agreement.stable_scale
#check QGCT.Agreement.invariant_scale
#print axioms QGCT.Agreement.invariant_scale

-- Decoding, noise and vector families
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Mode.network_iff
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Mode.network_iff
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Mode.born_iff
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Mode.born_iff
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.universal_families
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.universal_families

-- Exact gate costs and graph lower bounds
#check QGCT.Gap.PairTests.Isolation.chain_complexity
#print axioms QGCT.Gap.PairTests.Isolation.chain_complexity
#check QGCT.Gap.PairTests.Isolation.Promise.Sharp.balanced
#print axioms QGCT.Gap.PairTests.Isolation.Promise.Sharp.balanced
#check QGCT.Gap.PairTests.Isolation.Guard.Pack.weighted
#print axioms QGCT.Gap.PairTests.Isolation.Guard.Pack.weighted
#check QGCT.Gap.PairTests.Isolation.Guard.Toggle.both_signs
#print axioms QGCT.Gap.PairTests.Isolation.Guard.Toggle.both_signs
#check QGCT.Quantum.hamiltonian_crest_eventually
#print axioms QGCT.Quantum.hamiltonian_crest_eventually
#check QGCT.Quantum.hamiltonian_crest_circuits_eventually
#print axioms QGCT.Quantum.hamiltonian_crest_circuits_eventually

-- Oracle access and public labels
#check QGCT.Access.born
#print axioms QGCT.Access.born
#check QGCT.Access.hidden
#print axioms QGCT.Access.hidden
#check QGCT.Access.separation
#print axioms QGCT.Access.separation
#check QGCT.Access.joint_law
#print axioms QGCT.Access.joint_law
#check QGCT.Access.optimal
#print axioms QGCT.Access.optimal
#check QGCT.Access.many
#print axioms QGCT.Access.many
#check QGCT.Access.large
#print axioms QGCT.Access.large

-- What the price theorem requires
#check QGCT.price_polynomial_of_PPoly
#print axioms QGCT.price_polynomial_of_PPoly
#check QGCT.priceSeparation_iff
#print axioms QGCT.priceSeparation_iff
#check QGCT.P_ne_NP_of_price
#print axioms QGCT.P_ne_NP_of_price
#check QGCT.BooleanSemantics.homogeneousComponent_directedHamiltonian
#print axioms QGCT.BooleanSemantics.homogeneousComponent_directedHamiltonian
#check QGCT.BooleanSemantics.homogeneousComponent_of_computes_directedHamiltonian
#print axioms QGCT.BooleanSemantics.homogeneousComponent_of_computes_directedHamiltonian
#check QGCT.BooleanSemantics.LayerPrice.directedHamiltonian_le
#print axioms QGCT.BooleanSemantics.LayerPrice.directedHamiltonian_le
#check QGCT.BooleanSemantics.polynomiallyBounded_layerPrice
#print axioms QGCT.BooleanSemantics.polynomiallyBounded_layerPrice

-- Simultaneous arithmetic tests and gate counts
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Ladder.rank_bound
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Ladder.rank_bound
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Ladder.transport_cost
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Ladder.transport_cost
#check QGCT.Gap.PairTests.Isolation.Guard.Scatter.local_gap
#print axioms QGCT.Gap.PairTests.Isolation.Guard.Scatter.local_gap
#check QGCT.Quantum.hamiltonian_ridge_eventually
#print axioms QGCT.Quantum.hamiltonian_ridge_eventually
#check QGCT.Quantum.hamiltonian_ridge_circuits_eventually
#print axioms QGCT.Quantum.hamiltonian_ridge_circuits_eventually

-- Unique change of basis for every verifier
#check QGCT.Alignment.forced
#print axioms QGCT.Alignment.forced
#check QGCT.Alignment.equal_law
#print axioms QGCT.Alignment.equal_law
#check QGCT.Alignment.maximum
#print axioms QGCT.Alignment.maximum
#check QGCT.Alignment.minimum
#print axioms QGCT.Alignment.minimum
#check QGCT.Alignment.align_iff
#print axioms QGCT.Alignment.align_iff
#check QGCT.Alignment.table_rank
#print axioms QGCT.Alignment.table_rank
#check QGCT.Alignment.structural
#print axioms QGCT.Alignment.structural
#check QGCT.Alignment.unique_alignment
#print axioms QGCT.Alignment.unique_alignment
#check QGCT.Alignment.exact_rank
#print axioms QGCT.Alignment.exact_rank
#check QGCT.Alignment.uniform_goal
#print axioms QGCT.Alignment.uniform_goal
#check QGCT.Alignment.nonuniform_goal
#print axioms QGCT.Alignment.nonuniform_goal
#check QGCT.Alignment.decision_wire
#print axioms QGCT.Alignment.decision_wire
#check QGCT.Alignment.matching_cost
#print axioms QGCT.Alignment.matching_cost
#check QGCT.Alignment.price_cost
#print axioms QGCT.Alignment.price_cost
#check QGCT.Alignment.if_polynomial
#print axioms QGCT.Alignment.if_polynomial

-- Dual trace tests and exact quadrature
#check QGCT.Pairing.card_matched
#print axioms QGCT.Pairing.card_matched
#check QGCT.Pairing.average
#print axioms QGCT.Pairing.average
#check QGCT.Pairing.universal
#print axioms QGCT.Pairing.universal
#check QGCT.Pairing.factorization
#print axioms QGCT.Pairing.factorization
#check QGCT.Pairing.global
#print axioms QGCT.Pairing.global
#check QGCT.Pairing.coefficient
#print axioms QGCT.Pairing.coefficient
#check QGCT.Pairing.total
#print axioms QGCT.Pairing.total
#check QGCT.Pairing.threshold
#print axioms QGCT.Pairing.threshold
#check QGCT.Pairing.detected_eq
#print axioms QGCT.Pairing.detected_eq
#check QGCT.Pairing.affine_bound
#print axioms QGCT.Pairing.affine_bound
#check QGCT.Quadrature.realization
#print axioms QGCT.Quadrature.realization
#check QGCT.Quadrature.optimal
#print axioms QGCT.Quadrature.optimal
#check QGCT.Quadrature.on_bits
#print axioms QGCT.Quadrature.on_bits
#check QGCT.Quadrature.increment_forces
#print axioms QGCT.Quadrature.increment_forces
#check QGCT.Quadrature.two_first
#print axioms QGCT.Quadrature.two_first
#check QGCT.Quadrature.half_exact
#print axioms QGCT.Quadrature.half_exact
#check QGCT.Quadrature.half_size
#print axioms QGCT.Quadrature.half_size
#check QGCT.Quadrature.linear_lower
#print axioms QGCT.Quadrature.linear_lower
#check QGCT.Quadrature.sharp
#print axioms QGCT.Quadrature.sharp

-- Trace reconstruction on a short explicit verifier
#check QGCT.TraceRank.trace_width
#print axioms QGCT.TraceRank.trace_width
#check QGCT.TraceRank.sparse
#print axioms QGCT.TraceRank.sparse
#check QGCT.TraceRank.separation
#print axioms QGCT.TraceRank.separation
#check QGCT.TraceRank.check_valid
#print axioms QGCT.TraceRank.check_valid
#check QGCT.TraceRank.separation_euler
#print axioms QGCT.TraceRank.separation_euler
#check QGCT.TraceRank.twenty
#print axioms QGCT.TraceRank.twenty
#check QGCT.TraceRank.exists_rule
#print axioms QGCT.TraceRank.exists_rule
#check QGCT.TraceRank.not_polynomial
#print axioms QGCT.TraceRank.not_polynomial
#check QGCT.TraceRank.uniform_barrier
#print axioms QGCT.TraceRank.uniform_barrier

-- Selector costs and the graph coefficient
#check QGCT.Gap.Tuple.Indicator.arbitrary
#print axioms QGCT.Gap.Tuple.Indicator.arbitrary
#check QGCT.Gap.Tuple.Indicator.paid_only
#print axioms QGCT.Gap.Tuple.Indicator.paid_only
#check QGCT.Gap.Tuple.Probe.optimal
#print axioms QGCT.Gap.Tuple.Probe.optimal
#check QGCT.Gap.Tuple.Probe.tradeoff
#print axioms QGCT.Gap.Tuple.Probe.tradeoff
#check QGCT.Quantum.hamiltonian_cliff_eventually
#print axioms QGCT.Quantum.hamiltonian_cliff_eventually
#check QGCT.Quantum.hamiltonian_cliff_circuits_eventually
#print axioms QGCT.Quantum.hamiltonian_cliff_circuits_eventually

-- Integral gate cuts and the newer graph bound
#check QGCT.Boundary.exact_cost
#print axioms QGCT.Boundary.exact_cost
#check QGCT.Boundary.obstruction
#print axioms QGCT.Boundary.obstruction
#check QGCT.Boundary.mass
#print axioms QGCT.Boundary.mass
#check QGCT.Boundary.exponential
#print axioms QGCT.Boundary.exponential
#check QGCT.Boundary.polynomial_cap
#print axioms QGCT.Boundary.polynomial_cap
#check QGCT.Quantum.Residual.Peak.minimum
#print axioms QGCT.Quantum.Residual.Peak.minimum
#check QGCT.Quantum.hamiltonian_peak_eventually
#print axioms QGCT.Quantum.hamiltonian_peak_eventually
#check QGCT.Quantum.hamiltonian_peak_circuits_eventually
#print axioms QGCT.Quantum.hamiltonian_peak_circuits_eventually
#check QGCT.Quantum.hamiltonian_peak_all_circuits
#print axioms QGCT.Quantum.hamiltonian_peak_all_circuits

-- From output pools to individual bits and weighted graph estimates
#check QGCT.Gap.PairTests.Isolation.chain_spectrum
#print axioms QGCT.Gap.PairTests.Isolation.chain_spectrum
#check QGCT.Gap.PairTests.Isolation.exact_spectrum_transfer
#print axioms QGCT.Gap.PairTests.Isolation.exact_spectrum_transfer
#check QGCT.Gap.PairTests.Isolation.Promise.sparse_transfer
#print axioms QGCT.Gap.PairTests.Isolation.Promise.sparse_transfer
#check QGCT.Gap.PairTests.Isolation.Guard.Pack.complete
#print axioms QGCT.Gap.PairTests.Isolation.Guard.Pack.complete
#check QGCT.Gap.PairTests.Isolation.Guard.Pack.shift
#print axioms QGCT.Gap.PairTests.Isolation.Guard.Pack.shift
#check QGCT.Gap.PairTests.Isolation.Guard.Pack.resources
#print axioms QGCT.Gap.PairTests.Isolation.Guard.Pack.resources
#check QGCT.Gap.PairTests.Isolation.Guard.Toggle.exact_unequal
#print axioms QGCT.Gap.PairTests.Isolation.Guard.Toggle.exact_unequal
#check QGCT.Gap.PairTests.Isolation.Guard.Scatter.near_price
#print axioms QGCT.Gap.PairTests.Isolation.Guard.Scatter.near_price
#check QGCT.Gap.PairTests.Isolation.Guard.Scatter.local_randomized
#print axioms QGCT.Gap.PairTests.Isolation.Guard.Scatter.local_randomized
#check QGCT.Gap.Slices.Full.parity_exact
#print axioms QGCT.Gap.Slices.Full.parity_exact
#check QGCT.Gap.Slices.Full.direct_sum
#print axioms QGCT.Gap.Slices.Full.direct_sum
#check QGCT.Gap.Slices.Full.weighted_direct_sum
#print axioms QGCT.Gap.Slices.Full.weighted_direct_sum
#check QGCT.Gap.Slices.Full.dichotomy
#print axioms QGCT.Gap.Slices.Full.dichotomy
#check QGCT.Gap.Slices.Cut.Rows.rank
#print axioms QGCT.Gap.Slices.Cut.Rows.rank
#check QGCT.Gap.Slices.Cut.Rows.ratio
#print axioms QGCT.Gap.Slices.Cut.Rows.ratio
#check QGCT.Gap.Slices.Cut.Rows.parity_restored
#print axioms QGCT.Gap.Slices.Cut.Rows.parity_restored
#check QGCT.Gap.Slices.Cut.Rows.fixed_reserve
#print axioms QGCT.Gap.Slices.Cut.Rows.fixed_reserve
#check QGCT.BooleanSemantics.LayerPrice.directedHamiltonian_slack_le
#print axioms QGCT.BooleanSemantics.LayerPrice.directedHamiltonian_slack_le
#check QGCT.BooleanSemantics.exists_rep_with_jet_iff
#print axioms QGCT.BooleanSemantics.exists_rep_with_jet_iff

-- Translated coherent experiments and uniform changes of basis
#check QGCT.Masking.fixed_count_collision_iff
#print axioms QGCT.Masking.fixed_count_collision_iff
#check QGCT.Masking.Coherent.same_iff
#print axioms QGCT.Masking.Coherent.same_iff
#check QGCT.Masking.Coherent.anchor_coeff
#print axioms QGCT.Masking.Coherent.anchor_coeff
#check QGCT.Masking.Coherent.same_iff_place
#print axioms QGCT.Masking.Coherent.same_iff_place
#check QGCT.Masking.Coherent.acceptance
#print axioms QGCT.Masking.Coherent.acceptance
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Mode.polynomial
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Mode.polynomial
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.universal_systems
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.universal_systems
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.uniform_iff
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.uniform_iff
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.binary_minimum
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.binary_minimum
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.binary_optimum
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.binary_optimum
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.Family.common_limit
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.Family.common_limit
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.Family.common_price
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.Family.common_price

-- Sparse pools and balanced cells
#check QGCT.Gap.Tuple.Terminal.exact_batch
#print axioms QGCT.Gap.Tuple.Terminal.exact_batch
#check QGCT.Gap.Tuple.Sparse.Transfer.price
#print axioms QGCT.Gap.Tuple.Sparse.Transfer.price
#check QGCT.Gap.Tuple.Cells.equivalence
#print axioms QGCT.Gap.Tuple.Cells.equivalence
#check QGCT.Gap.Tuple.Cells.large_iff
#print axioms QGCT.Gap.Tuple.Cells.large_iff

-- Full rank references and sparse labels
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.universal_panels
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.universal_panels
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.Spread.rank_interval
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.Spread.rank_interval
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.Spread.context
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.Spread.context
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.uniform_lower
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.uniform_lower
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.uniform_minimum
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.uniform_minimum
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.Family.alignment
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.Family.alignment

-- Exact tests for reversible transport
#check QGCT.Transport.interpolate
#print axioms QGCT.Transport.interpolate
#check QGCT.Transport.profile
#print axioms QGCT.Transport.profile
#check QGCT.Transport.prescribe
#print axioms QGCT.Transport.prescribe
#check QGCT.Transport.recognition
#print axioms QGCT.Transport.recognition
#check QGCT.Transport.criterion
#print axioms QGCT.Transport.criterion
#check QGCT.Transport.correction
#print axioms QGCT.Transport.correction
#check QGCT.Transport.exact_columns
#print axioms QGCT.Transport.exact_columns
#check QGCT.Transport.orbit_criterion
#print axioms QGCT.Transport.orbit_criterion
#check QGCT.Transport.observation_criterion
#print axioms QGCT.Transport.observation_criterion
#check QGCT.Transport.large_spaces
#print axioms QGCT.Transport.large_spaces
#check QGCT.Transport.large_space
#print axioms QGCT.Transport.large_space

-- Local tests and invariant subspaces
#check QGCT.Transport.stable_pieces
#print axioms QGCT.Transport.stable_pieces
#check QGCT.Transport.local_extension
#print axioms QGCT.Transport.local_extension
#check QGCT.Transport.graph_test
#print axioms QGCT.Transport.graph_test
#check QGCT.Transport.commutes_turn
#print axioms QGCT.Transport.commutes_turn
#check QGCT.Transport.local_test
#print axioms QGCT.Transport.local_test
#check QGCT.Transport.local_profile
#print axioms QGCT.Transport.local_profile
#check QGCT.Transport.invariant_space
#print axioms QGCT.Transport.invariant_space
#check QGCT.Transport.code_iff
#print axioms QGCT.Transport.code_iff

-- Sharpened finite bounds and reductions
#check QGCT.Gap.Tuple.Terminal.rigid
#print axioms QGCT.Gap.Tuple.Terminal.rigid
#check QGCT.Gap.Tuple.Sparse.uniform_iff
#print axioms QGCT.Gap.Tuple.Sparse.uniform_iff
#check QGCT.Gap.Tuple.Cells.Excess.constant_iff
#print axioms QGCT.Gap.Tuple.Cells.Excess.constant_iff
#check QGCT.Gap.Tuple.Cells.Excess.polynomial_iff
#print axioms QGCT.Gap.Tuple.Cells.Excess.polynomial_iff
#check QGCT.Gap.Tuple.Cells.Excess.late_polynomial_iff
#print axioms QGCT.Gap.Tuple.Cells.Excess.late_polynomial_iff
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.uniform_price_gap
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.uniform_price_gap
#check QGCT.Quantum.hamiltonian_contour_eventually
#print axioms QGCT.Quantum.hamiltonian_contour_eventually
#check QGCT.Quantum.hamiltonian_contour_circuits_eventually
#print axioms QGCT.Quantum.hamiltonian_contour_circuits_eventually
#check QGCT.Quantum.hamiltonian_contour_ratio
#print axioms QGCT.Quantum.hamiltonian_contour_ratio

-- Marginal rank and the obstruction without a baseline
#check QGCT.Refinement.cancellation
#print axioms QGCT.Refinement.cancellation
#check QGCT.Refinement.increment
#print axioms QGCT.Refinement.increment
#check QGCT.Refinement.code_maximum
#print axioms QGCT.Refinement.code_maximum
#check QGCT.Refinement.loss_le_edits
#print axioms QGCT.Refinement.loss_le_edits
#check QGCT.Refinement.edits_le_loss
#print axioms QGCT.Refinement.edits_le_loss
#check QGCT.Refinement.price_step
#print axioms QGCT.Refinement.price_step
#check QGCT.Refinement.tariff_step
#print axioms QGCT.Refinement.tariff_step
#check QGCT.Refinement.tariff_ceiling
#print axioms QGCT.Refinement.tariff_ceiling

-- Exact realization above a fixed baseline
#check QGCT.Cycles.orbit_rank_general
#print axioms QGCT.Cycles.orbit_rank_general
#check QGCT.Cycles.one_bit_pool
#print axioms QGCT.Cycles.one_bit_pool
#check QGCT.Cycles.universal_pool
#print axioms QGCT.Cycles.universal_pool
#check QGCT.Centered.Clock.lower
#print axioms QGCT.Centered.Clock.lower
#check QGCT.Centered.Clock.attained
#print axioms QGCT.Centered.Clock.attained
#check QGCT.Centered.Clock.price
#print axioms QGCT.Centered.Clock.price
#check QGCT.Centered.realize
#print axioms QGCT.Centered.realize
#check QGCT.Centered.formula
#print axioms QGCT.Centered.formula
#check QGCT.Centered.offset
#print axioms QGCT.Centered.offset
#check QGCT.Centered.strictly_reflects
#print axioms QGCT.Centered.strictly_reflects
#check QGCT.Centered.full_table
#print axioms QGCT.Centered.full_table
#check QGCT.Centered.universal
#print axioms QGCT.Centered.universal
#check QGCT.Centered.price_table
#print axioms QGCT.Centered.price_table
#check QGCT.Centered.encode_price
#print axioms QGCT.Centered.encode_price
#check QGCT.Centered.bounded
#print axioms QGCT.Centered.bounded
#check QGCT.Centered.exact_circuits
#print axioms QGCT.Centered.exact_circuits
#check QGCT.Centered.polynomial_iff
#print axioms QGCT.Centered.polynomial_iff
#check QGCT.Centered.transfer
#print axioms QGCT.Centered.transfer
#check QGCT.Centered.sufficient
#print axioms QGCT.Centered.sufficient

-- Library costs, hidden signals and unrestricted gate bounds
#check QGCT.Gap.Tuple.Cells.Edges.limit
#print axioms QGCT.Gap.Tuple.Cells.Edges.limit
#check QGCT.Gap.Tuple.Cells.Crossing.two_copy
#print axioms QGCT.Gap.Tuple.Cells.Crossing.two_copy
#check QGCT.Gap.Tuple.Cells.Crossing.strict
#print axioms QGCT.Gap.Tuple.Cells.Crossing.strict
#check QGCT.Secret.universal
#print axioms QGCT.Secret.universal
#check QGCT.Quantum.hamiltonian_tide_eventually
#print axioms QGCT.Quantum.hamiltonian_tide_eventually
#check QGCT.Quantum.hamiltonian_tide_circuits_eventually
#print axioms QGCT.Quantum.hamiltonian_tide_circuits_eventually
#check QGCT.Quantum.hamiltonian_tide_ratio
#print axioms QGCT.Quantum.hamiltonian_tide_ratio
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.Family.assembly
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.Family.assembly
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.LabelSupport.forced_eigenspace
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.LabelSupport.forced_eigenspace
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.LabelSupport.all_integral_minimum
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.LabelSupport.all_integral_minimum
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.uniform_spectral_minimum
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.uniform_spectral_minimum
#check QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.uniform_spectral_price
#print axioms QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber.uniform_spectral_price

-- Circuit catalogs and measured prices without an optimal table
#check QGCT.Catalog.decode_encode
#print axioms QGCT.Catalog.decode_encode
#check QGCT.Catalog.minimal_bits
#print axioms QGCT.Catalog.minimal_bits
#check QGCT.Catalog.bits_log
#print axioms QGCT.Catalog.bits_log
#check QGCT.Catalog.width_interval
#print axioms QGCT.Catalog.width_interval
#check QGCT.Catalog.cover_iff
#print axioms QGCT.Catalog.cover_iff
#check QGCT.Catalog.uniform_iff
#print axioms QGCT.Catalog.uniform_iff
#check QGCT.Centered.menu_clock
#print axioms QGCT.Centered.menu_clock
#check QGCT.Centered.menu_minimum
#print axioms QGCT.Centered.menu_minimum
#check QGCT.Centered.menu_formula
#print axioms QGCT.Centered.menu_formula
#check QGCT.Centered.menu_index
#print axioms QGCT.Centered.menu_index
#check QGCT.Centered.readout_eq
#print axioms QGCT.Centered.readout_eq
#check QGCT.Centered.program_rank
#print axioms QGCT.Centered.program_rank
#check QGCT.Centered.program_test
#print axioms QGCT.Centered.program_test
#check QGCT.Centered.width_bound
#print axioms QGCT.Centered.width_bound
#check QGCT.Centered.program_exact
#print axioms QGCT.Centered.program_exact
#check QGCT.Centered.explicit_transfer
#print axioms QGCT.Centered.explicit_transfer
#check QGCT.Centered.probe_singleton
#print axioms QGCT.Centered.probe_singleton
#check QGCT.Centered.polynomial_width
#print axioms QGCT.Centered.polynomial_width
#check QGCT.Centered.probe_transfer
#print axioms QGCT.Centered.probe_transfer
#check QGCT.Centered.probe_sufficient
#print axioms QGCT.Centered.probe_sufficient

-- Local switches, quadratic Frobenius data and a one-rank gap
#check QGCT.Cycles.Switching.bridge_minimum
#print axioms QGCT.Cycles.Switching.bridge_minimum
#check QGCT.Cycles.Switching.Coverage.threshold
#print axioms QGCT.Cycles.Switching.Coverage.threshold
#check QGCT.Routing.validity
#print axioms QGCT.Routing.validity
#check QGCT.Routing.net_minimum
#print axioms QGCT.Routing.net_minimum
#check QGCT.Routing.row_count
#print axioms QGCT.Routing.row_count
#check QGCT.Routing.correct
#print axioms QGCT.Routing.correct
#check QGCT.Routing.accepted
#print axioms QGCT.Routing.accepted
#check QGCT.Routing.minimum
#print axioms QGCT.Routing.minimum
#check QGCT.Routing.detector
#print axioms QGCT.Routing.detector
#check QGCT.Routing.joint_iff
#print axioms QGCT.Routing.joint_iff
#check QGCT.Routing.arith_eq
#print axioms QGCT.Routing.arith_eq
#check QGCT.Routing.arithmetic_minimum
#print axioms QGCT.Routing.arithmetic_minimum
#check QGCT.Routing.polynomial_rows
#print axioms QGCT.Routing.polynomial_rows
#check QGCT.Routing.polynomial_marks
#print axioms QGCT.Routing.polynomial_marks
#check QGCT.Routing.transfer
#print axioms QGCT.Routing.transfer
#check QGCT.Routing.sufficient
#print axioms QGCT.Routing.sufficient

-- Monotone circuits, catalogs and distinct changes
#check QGCT.Cycles.Switching.Binary.Circuit.linear_price
#print axioms QGCT.Cycles.Switching.Binary.Circuit.linear_price
#check QGCT.Cycles.Switching.Marking.Realizes.row_lower
#print axioms QGCT.Cycles.Switching.Marking.Realizes.row_lower
#check QGCT.Catalog.Reduced.capped_exact
#print axioms QGCT.Catalog.Reduced.capped_exact
#check QGCT.Catalog.Reduced.capped_competitor
#print axioms QGCT.Catalog.Reduced.capped_competitor
#check QGCT.Catalog.global_sqrt
#print axioms QGCT.Catalog.global_sqrt
#check QGCT.Quantum.Echo.gate_changes
#print axioms QGCT.Quantum.Echo.gate_changes
#check QGCT.Quantum.Echo.tradeoff
#print axioms QGCT.Quantum.Echo.tradeoff

-- Cyclic grading, Born return, tensor cost and Frobenius optimization
#check QGCT.Return.splitTimes
#print axioms QGCT.Return.splitTimes
#check QGCT.Return.amplification
#print axioms QGCT.Return.amplification
#check QGCT.Return.rank_identity
#print axioms QGCT.Return.rank_identity
#check QGCT.Return.turn_minimum
#print axioms QGCT.Return.turn_minimum
#check QGCT.Return.physical_minimum
#print axioms QGCT.Return.physical_minimum
#check QGCT.Return.free_iff
#print axioms QGCT.Return.free_iff
#check QGCT.Return.blocked
#print axioms QGCT.Return.blocked
#check QGCT.Return.opened
#print axioms QGCT.Return.opened
#check QGCT.Return.best_state
#print axioms QGCT.Return.best_state
#check QGCT.Return.character
#print axioms QGCT.Return.character
#check QGCT.Return.return_character
#print axioms QGCT.Return.return_character
#check QGCT.Return.realizes
#print axioms QGCT.Return.realizes
#check QGCT.Return.first_trace
#print axioms QGCT.Return.first_trace
#check QGCT.Return.peak
#print axioms QGCT.Return.peak
#check QGCT.Return.spectral_eq
#print axioms QGCT.Return.spectral_eq
#check QGCT.Return.spectral_maximum
#print axioms QGCT.Return.spectral_maximum
#check QGCT.Return.measurements
#print axioms QGCT.Return.measurements
#check QGCT.Return.wins
#print axioms QGCT.Return.wins
#check QGCT.Return.unified
#print axioms QGCT.Return.unified
#check QGCT.Return.price_transfer
#print axioms QGCT.Return.price_transfer

-- Uniform time, binary SAT and the two orders of limits
#check QGCT.Prefix.fixed_index
#print axioms QGCT.Prefix.fixed_index
#check QGCT.Prefix.compact
#print axioms QGCT.Prefix.compact
#check QGCT.Prefix.polynomial
#print axioms QGCT.Prefix.polynomial
#check QGCT.Prefix.uniform
#print axioms QGCT.Prefix.uniform
#check QGCT.Prefix.decision
#print axioms QGCT.Prefix.decision
#check QGCT.Prefix.simultaneous
#print axioms QGCT.Prefix.simultaneous
#check QGCT.Prefix.price_transfer
#print axioms QGCT.Prefix.price_transfer
#check QGCT.Prefix.transfer
#print axioms QGCT.Prefix.transfer
#check QGCT.Prefix.memorized
#print axioms QGCT.Prefix.memorized
#check QGCT.Prefix.machine_limit
#print axioms QGCT.Prefix.machine_limit
#check QGCT.Prefix.dichotomy
#print axioms QGCT.Prefix.dichotomy
#check QGCT.Prefix.eventually_all
#print axioms QGCT.Prefix.eventually_all
#check QGCT.Prefix.eventually_none
#print axioms QGCT.Prefix.eventually_none
#check QGCT.Prefix.limits_exist
#print axioms QGCT.Prefix.limits_exist
#check QGCT.Prefix.finite_first
#print axioms QGCT.Prefix.finite_first
#check QGCT.Prefix.uniform_first
#print axioms QGCT.Prefix.uniform_first
#check QGCT.Prefix.commute
#print axioms QGCT.Prefix.commute
#check QGCT.Prefix.double_limit
#print axioms QGCT.Prefix.double_limit
#check QGCT.Prefix.complete
#print axioms QGCT.Prefix.complete
#check QGCT.Prefix.sat_language
#print axioms QGCT.Prefix.sat_language
#check QGCT.Prefix.uniform_sat
#print axioms QGCT.Prefix.uniform_sat
#check QGCT.Prefix.fixed_limit
#print axioms QGCT.Prefix.fixed_limit
#check QGCT.Prefix.fixed_test
#print axioms QGCT.Prefix.fixed_test
#check QGCT.Prefix.fixed_price
#print axioms QGCT.Prefix.fixed_price
#check QGCT.Prefix.nonuniform_sat
#print axioms QGCT.Prefix.nonuniform_sat
#check QGCT.Prefix.circuit_sat
#print axioms QGCT.Prefix.circuit_sat

-- Global menus, inverse limits and changes across gates
#check QGCT.Catalog.sharp_global
#print axioms QGCT.Catalog.sharp_global
#check QGCT.Catalog.Tail.fixed_language
#print axioms QGCT.Catalog.Tail.fixed_language
#check QGCT.Catalog.Tail.extremes
#print axioms QGCT.Catalog.Tail.extremes
#check QGCT.Catalog.Tail.PPoly_iff_common
#print axioms QGCT.Catalog.Tail.PPoly_iff_common
#check QGCT.Cycles.Switching.Rectangles.inverse_obstruction
#print axioms QGCT.Cycles.Switching.Rectangles.inverse_obstruction
#check QGCT.Cycles.Switching.Quantified.forced_eq
#print axioms QGCT.Cycles.Switching.Quantified.forced_eq
#check QGCT.Quantum.Pulse.combined
#print axioms QGCT.Quantum.Pulse.combined
#check QGCT.Quantum.Parity.average
#print axioms QGCT.Quantum.Parity.average
#check QGCT.Quantum.Parity.exceeds
#print axioms QGCT.Quantum.Parity.exceeds
#check QGCT.Quantum.Counter.obstruction
#print axioms QGCT.Quantum.Counter.obstruction

-- A specified SAT verifier, exact rank and sharp noise tolerance
#check QGCT.Prefix.decoded
#print axioms QGCT.Prefix.decoded
#check QGCT.Prefix.concrete_eq
#print axioms QGCT.Prefix.concrete_eq
#check QGCT.Prefix.sat_length
#print axioms QGCT.Prefix.sat_length
#check QGCT.Prefix.sat_check
#print axioms QGCT.Prefix.sat_check
#check QGCT.Prefix.cutoff_bounded
#print axioms QGCT.Prefix.cutoff_bounded
#check QGCT.Prefix.infinite
#print axioms QGCT.Prefix.infinite
#check QGCT.Prefix.unbounded_counts
#print axioms QGCT.Prefix.unbounded_counts
#check QGCT.Prefix.grid_real
#print axioms QGCT.Prefix.grid_real
#check QGCT.Prefix.triangular
#print axioms QGCT.Prefix.triangular
#check QGCT.Prefix.grid_rank
#print axioms QGCT.Prefix.grid_rank
#check QGCT.Prefix.rank_limit
#print axioms QGCT.Prefix.rank_limit
#check QGCT.Prefix.sat_rank
#print axioms QGCT.Prefix.sat_rank
#check QGCT.Prefix.packing
#print axioms QGCT.Prefix.packing
#check QGCT.Prefix.approximate_rank
#print axioms QGCT.Prefix.approximate_rank
#check QGCT.Prefix.flat_accurate
#print axioms QGCT.Prefix.flat_accurate
#check QGCT.Prefix.sharp_sat
#print axioms QGCT.Prefix.sharp_sat
#check QGCT.Prefix.grid_price
#print axioms QGCT.Prefix.grid_price
#check QGCT.Prefix.form_iff
#print axioms QGCT.Prefix.form_iff
#check QGCT.Prefix.networks
#print axioms QGCT.Prefix.networks
#check QGCT.Prefix.networks_exact
#print axioms QGCT.Prefix.networks_exact
#check QGCT.Prefix.polynomial_rows
#print axioms QGCT.Prefix.polynomial_rows
#check QGCT.Prefix.polynomial_marks
#print axioms QGCT.Prefix.polynomial_marks

-- Local Frobenius factors, lost information and cofinite rigidity
#check QGCT.Return.trace_rank_iff
#print axioms QGCT.Return.trace_rank_iff
#check QGCT.Return.powered
#print axioms QGCT.Return.powered
#check QGCT.Return.rigid
#print axioms QGCT.Return.rigid
#check QGCT.Return.factor_conj
#print axioms QGCT.Return.factor_conj
#check QGCT.Return.place_iff
#print axioms QGCT.Return.place_iff
#check QGCT.Return.detects_odd
#print axioms QGCT.Return.detects_odd
#check QGCT.Return.visible_eq
#print axioms QGCT.Return.visible_eq
#check QGCT.Return.population
#print axioms QGCT.Return.population
#check QGCT.Return.discrepancy
#print axioms QGCT.Return.discrepancy
#check QGCT.Return.robust_conjugacy
#print axioms QGCT.Return.robust_conjugacy
#check QGCT.Return.large_odd
#print axioms QGCT.Return.large_odd
#check QGCT.Return.cofinite_iff
#print axioms QGCT.Return.cofinite_iff
#check QGCT.Return.odd_distance
#print axioms QGCT.Return.odd_distance
#check QGCT.Return.reference_graded
#print axioms QGCT.Return.reference_graded
#check QGCT.Return.accepts_clock
#print axioms QGCT.Return.accepts_clock
#check QGCT.Return.path_of_clock
#print axioms QGCT.Return.path_of_clock
#check QGCT.Return.report_eq
#print axioms QGCT.Return.report_eq
#check QGCT.Return.benchmark_eq
#print axioms QGCT.Return.benchmark_eq
#check QGCT.Return.fixed_iff
#print axioms QGCT.Return.fixed_iff
#check QGCT.Return.compare_at
#print axioms QGCT.Return.compare_at
#check QGCT.Return.feasible
#print axioms QGCT.Return.feasible
#check QGCT.Return.local_test
#print axioms QGCT.Return.local_test
#check QGCT.Return.almost_iff
#print axioms QGCT.Return.almost_iff
#check QGCT.Return.pointwise
#print axioms QGCT.Return.pointwise
#check QGCT.Return.minimum_loss
#print axioms QGCT.Return.minimum_loss
#check QGCT.Return.split_minimum
#print axioms QGCT.Return.split_minimum

-- One fixed verifier and one closed point
#check QGCT.Prefix.place_match
#print axioms QGCT.Prefix.place_match
#check QGCT.Prefix.odd_test
#print axioms QGCT.Prefix.odd_test
#check QGCT.Prefix.cofinite_test
#print axioms QGCT.Prefix.cofinite_test
#check QGCT.Prefix.readout
#print axioms QGCT.Prefix.readout
#check QGCT.Prefix.panel_eq
#print axioms QGCT.Prefix.panel_eq
#check QGCT.Prefix.euler_rank
#print axioms QGCT.Prefix.euler_rank
#check QGCT.Prefix.euler_cost
#print axioms QGCT.Prefix.euler_cost

-- One phase and an explicit real measurement
#check QGCT.Interference.turn_transcendental
#print axioms QGCT.Interference.turn_transcendental
#check QGCT.Interference.walk_unitary
#print axioms QGCT.Interference.walk_unitary
#check QGCT.Interference.walk_iff
#print axioms QGCT.Interference.walk_iff
#check QGCT.Interference.total
#print axioms QGCT.Interference.total
#check QGCT.Interference.positive_iff
#print axioms QGCT.Interference.positive_iff
#check QGCT.Interference.dilation_unitary
#print axioms QGCT.Interference.dilation_unitary
#check QGCT.Interference.first_block
#print axioms QGCT.Interference.first_block
#check QGCT.Interference.post_eq
#print axioms QGCT.Interference.post_eq
#check QGCT.Interference.post_zero
#print axioms QGCT.Interference.post_zero
#check QGCT.Interference.post_bound
#print axioms QGCT.Interference.post_bound
#check QGCT.Interference.post_total
#print axioms QGCT.Interference.post_total
#check QGCT.Interference.channel_bound
#print axioms QGCT.Interference.channel_bound
#check QGCT.Interference.miss_bound
#print axioms QGCT.Interference.miss_bound
#check QGCT.Interference.hit_valid
#print axioms QGCT.Interference.hit_valid
#check QGCT.Prefix.single
#print axioms QGCT.Prefix.single
#check QGCT.Prefix.local_light
#print axioms QGCT.Prefix.local_light
#check QGCT.Prefix.budget
#print axioms QGCT.Prefix.budget
#check QGCT.Prefix.circuit_form
#print axioms QGCT.Prefix.circuit_form
#check QGCT.Prefix.photo_accurate
#print axioms QGCT.Prefix.photo_accurate
#check QGCT.Prefix.physical
#print axioms QGCT.Prefix.physical

-- Ordered matrices in real inner product spaces
#check QGCT.Factorization.spread
#print axioms QGCT.Factorization.spread
#check QGCT.Factorization.descent
#print axioms QGCT.Factorization.descent
#check QGCT.Factorization.energy_finite
#print axioms QGCT.Factorization.energy_finite
#check QGCT.Factorization.dyadic
#print axioms QGCT.Factorization.dyadic
#check QGCT.Factorization.coordinates
#print axioms QGCT.Factorization.coordinates
#check QGCT.Factorization.quadratic
#print axioms QGCT.Factorization.quadratic
#check QGCT.Prefix.grid_obstruction
#print axioms QGCT.Prefix.grid_obstruction
#check QGCT.Prefix.grid_budget
#print axioms QGCT.Prefix.grid_budget
#check QGCT.Prefix.hilbert_sat
#print axioms QGCT.Prefix.hilbert_sat
#check QGCT.Prefix.square_rank
#print axioms QGCT.Prefix.square_rank

-- Universal tests and factorial clause growth
#check QGCT.Cycles.Switching.Quantified.witness_price
#print axioms QGCT.Cycles.Switching.Quantified.witness_price
#check QGCT.Cycles.Switching.Quantified.binary_iff_elimination
#print axioms QGCT.Cycles.Switching.Quantified.binary_iff_elimination
#check QGCT.Cycles.Switching.Quantified.uniform_iff_elimination
#print axioms QGCT.Cycles.Switching.Quantified.uniform_iff_elimination
#check QGCT.Cycles.Switching.Quantified.veto_le_base
#print axioms QGCT.Cycles.Switching.Quantified.veto_le_base
#check QGCT.Cycles.Switching.Profiles.loss_exact
#print axioms QGCT.Cycles.Switching.Profiles.loss_exact
#check QGCT.Cycles.Switching.Profiles.factorial_price
#print axioms QGCT.Cycles.Switching.Profiles.factorial_price
#check QGCT.Cycles.Switching.Profiles.frob_price
#print axioms QGCT.Cycles.Switching.Profiles.frob_price
#check QGCT.Cycles.Switching.Profiles.global_price
#print axioms QGCT.Cycles.Switching.Profiles.global_price
#check QGCT.Cycles.Switching.Profiles.local_price
#print axioms QGCT.Cycles.Switching.Profiles.local_price
#check QGCT.Cycles.Switching.Signed.threshold_lower
#print axioms QGCT.Cycles.Switching.Signed.threshold_lower

-- Simultaneous profiles and nonlinear gates
#check QGCT.Catalog.Sparse.PPoly_iff_swap
#print axioms QGCT.Catalog.Sparse.PPoly_iff_swap
#check QGCT.Catalog.Sparse.sharp_budget
#print axioms QGCT.Catalog.Sparse.sharp_budget
#check QGCT.Catalog.Sparse.eventual_count
#print axioms QGCT.Catalog.Sparse.eventual_count
#check QGCT.Catalog.Unary.half_exact
#print axioms QGCT.Catalog.Unary.half_exact
#check QGCT.Quantum.Nonlinear.nonlinear_changes
#print axioms QGCT.Quantum.Nonlinear.nonlinear_changes
#check QGCT.Quantum.Nonlinear.shannon_lower
#print axioms QGCT.Quantum.Nonlinear.shannon_lower
#check QGCT.Quantum.CounterEntropy.obstruction
#print axioms QGCT.Quantum.CounterEntropy.obstruction

-- Three actual SAT thresholds in the pinned enumeration
#check QGCT.First.through_zero
#print axioms QGCT.First.through_zero
#check QGCT.First.first_gap
#print axioms QGCT.First.first_gap
#check QGCT.First.pair_lower
#print axioms QGCT.First.pair_lower
#check QGCT.First.through_two
#print axioms QGCT.First.through_two
#check QGCT.First.four_lower
#print axioms QGCT.First.four_lower
#check QGCT.First.first_increase
#print axioms QGCT.First.first_increase
#check QGCT.First.second_increase
#print axioms QGCT.First.second_increase
#check QGCT.First.conflict
#print axioms QGCT.First.conflict
#check QGCT.First.rank_three
#print axioms QGCT.First.rank_three
#check QGCT.First.eventually_three
#print axioms QGCT.First.eventually_three
#check QGCT.First.missed
#print axioms QGCT.First.missed

-- Vanishing margins and exact rowwise error budgets
#check QGCT.Prefix.soft_mem
#print axioms QGCT.Prefix.soft_mem
#check QGCT.Prefix.soft_accurate
#print axioms QGCT.Prefix.soft_accurate
#check QGCT.Prefix.soft_rank
#print axioms QGCT.Prefix.soft_rank
#check QGCT.Prefix.soft_price
#print axioms QGCT.Prefix.soft_price
#check QGCT.Prefix.cheap_margin
#print axioms QGCT.Prefix.cheap_margin
#check QGCT.Chain.optimum
#print axioms QGCT.Chain.optimum
#check QGCT.Chain.criterion
#print axioms QGCT.Chain.criterion
#check QGCT.Chain.minimax
#print axioms QGCT.Chain.minimax
#check QGCT.Chain.bounded
#print axioms QGCT.Chain.bounded

-- Collision constraints, shared subcircuits and gluing
#check QGCT.Catalog.Pivot.main_bounds
#print axioms QGCT.Catalog.Pivot.main_bounds
#check QGCT.Catalog.Pivot.singleton_packing
#print axioms QGCT.Catalog.Pivot.singleton_packing
#check QGCT.Catalog.Pivot.singleton_penalty
#print axioms QGCT.Catalog.Pivot.singleton_penalty
#check QGCT.Quantum.Universal.preserve
#print axioms QGCT.Quantum.Universal.preserve
#check QGCT.Quantum.Universal.live_preserve
#print axioms QGCT.Quantum.Universal.live_preserve
#check QGCT.Quantum.Universal.obstruction
#print axioms QGCT.Quantum.Universal.obstruction
#check QGCT.Quantum.Universal.additive
#print axioms QGCT.Quantum.Universal.additive
#check QGCT.Quantum.Universal.live_complexity
#print axioms QGCT.Quantum.Universal.live_complexity
#check QGCT.Cycles.Switching.Signed.threshold_separation
#print axioms QGCT.Cycles.Switching.Signed.threshold_separation
#check QGCT.Cycles.Switching.Signed.threshold_exponential
#print axioms QGCT.Cycles.Switching.Signed.threshold_exponential
#check QGCT.Cycles.Switching.Signed.Boundary.sharp
#print axioms QGCT.Cycles.Switching.Signed.Boundary.sharp
#check QGCT.Cycles.Switching.Signed.Boundary.frob_sharp
#print axioms QGCT.Cycles.Switching.Signed.Boundary.frob_sharp
#check QGCT.Cycles.PrefixGeometry.tagged_frobenius
#print axioms QGCT.Cycles.PrefixGeometry.tagged_frobenius
#check QGCT.Cycles.PrefixGeometry.two_frob_rigid
#print axioms QGCT.Cycles.PrefixGeometry.two_frob_rigid

-- Common column testing of the binary comparison table
#check QGCT.Prefix.column_law
#print axioms QGCT.Prefix.column_law
#check QGCT.Prefix.bounded_price
#print axioms QGCT.Prefix.bounded_price

-- Half-step rotation and the unique sharp joint law
#check QGCT.Contrast.expansion
#print axioms QGCT.Contrast.expansion
#check QGCT.Contrast.isometry
#print axioms QGCT.Contrast.isometry
#check QGCT.Contrast.square_row
#print axioms QGCT.Contrast.square_row
#check QGCT.Contrast.square_last
#print axioms QGCT.Contrast.square_last
#check QGCT.Contrast.dual_rank
#print axioms QGCT.Contrast.dual_rank
#check QGCT.Contrast.optimum
#print axioms QGCT.Contrast.optimum
#check QGCT.Contrast.width_bounds
#print axioms QGCT.Contrast.width_bounds
#check QGCT.Contrast.exact_budget
#print axioms QGCT.Contrast.exact_budget
#check QGCT.Contrast.worst
#print axioms QGCT.Contrast.worst
#check QGCT.Contrast.unique
#print axioms QGCT.Contrast.unique
#check QGCT.Contrast.level_step
#print axioms QGCT.Contrast.level_step
#check QGCT.Contrast.level_missing
#print axioms QGCT.Contrast.level_missing
#check QGCT.Contrast.resolution
#print axioms QGCT.Contrast.resolution
#check QGCT.Contrast.annihilate
#print axioms QGCT.Contrast.annihilate
#check QGCT.Contrast.joint_rank
#print axioms QGCT.Contrast.joint_rank
#check QGCT.Contrast.extremal_rank
#print axioms QGCT.Contrast.extremal_rank
#check QGCT.Contrast.mse_rank
#print axioms QGCT.Contrast.mse_rank
#check QGCT.Contrast.hard_law
#print axioms QGCT.Contrast.hard_law
#check QGCT.Contrast.sampling
#print axioms QGCT.Contrast.sampling

-- Sequential input and a uniform time–space barrier
#check QGCT.Catalog.Split.Rejects.average
#print axioms QGCT.Catalog.Split.Rejects.average
#check QGCT.Catalog.Split.Rejects.product
#print axioms QGCT.Catalog.Split.Rejects.product
#check QGCT.Catalog.Split.sat_rank
#print axioms QGCT.Catalog.Split.sat_rank
#check QGCT.Catalog.Split.sat_accept
#print axioms QGCT.Catalog.Split.sat_accept
#check QGCT.Catalog.Split.match_time
#print axioms QGCT.Catalog.Split.match_time
#check QGCT.Catalog.Split.sat_time
#print axioms QGCT.Catalog.Split.sat_time
#check QGCT.Catalog.Split.sat_product
#print axioms QGCT.Catalog.Split.sat_product
#check QGCT.Catalog.Split.sat_time_space
#print axioms QGCT.Catalog.Split.sat_time_space
#check QGCT.Catalog.Split.hard_negative
#print axioms QGCT.Catalog.Split.hard_negative
#check QGCT.Catalog.Split.intersection_bound
#print axioms QGCT.Catalog.Split.intersection_bound
#check QGCT.Catalog.Split.universal_comparison
#print axioms QGCT.Catalog.Split.universal_comparison
#check QGCT.Catalog.Split.Lookup.universal
#print axioms QGCT.Catalog.Split.Lookup.universal
#check QGCT.Catalog.Split.UniformCost.fixed_sat
#print axioms QGCT.Catalog.Split.UniformCost.fixed_sat
#check QGCT.Catalog.Split.UniformCost.under_quadratic
#print axioms QGCT.Catalog.Split.UniformCost.under_quadratic
#check QGCT.Catalog.Split.UniformCost.any_unbounded_divisor
#print axioms QGCT.Catalog.Split.UniformCost.any_unbounded_divisor
#check QGCT.Catalog.Split.UniformCost.uniform_barrier
#print axioms QGCT.Catalog.Split.UniformCost.uniform_barrier
#check QGCT.Catalog.Split.UniformCost.strict_above
#print axioms QGCT.Catalog.Split.UniformCost.strict_above

-- Information preserved by masked SAT measurements
#check QGCT.Cycles.PrefixGeometry.card_masks
#print axioms QGCT.Cycles.PrefixGeometry.card_masks
#check QGCT.Cycles.PrefixGeometry.width_masks
#print axioms QGCT.Cycles.PrefixGeometry.width_masks
#check QGCT.Cycles.PrefixGeometry.glue_masks
#print axioms QGCT.Cycles.PrefixGeometry.glue_masks
#check QGCT.Cycles.PrefixGeometry.same_counts
#print axioms QGCT.Cycles.PrefixGeometry.same_counts
#check QGCT.Cycles.PrefixGeometry.prefix_cutoff
#print axioms QGCT.Cycles.PrefixGeometry.prefix_cutoff
#check QGCT.Cycles.PrefixGeometry.simultaneous_sat_iff
#print axioms QGCT.Cycles.PrefixGeometry.simultaneous_sat_iff
#check QGCT.Cycles.PrefixGeometry.grid_of_one_place
#print axioms QGCT.Cycles.PrefixGeometry.grid_of_one_place
#check QGCT.Cycles.PrefixGeometry.rival_frobenius
#print axioms QGCT.Cycles.PrefixGeometry.rival_frobenius
#check QGCT.Cycles.PrefixGeometry.rival_full_fails
#print axioms QGCT.Cycles.PrefixGeometry.rival_full_fails
#check QGCT.Cycles.PrefixGeometry.rival_complete
#print axioms QGCT.Cycles.PrefixGeometry.rival_complete
#check QGCT.Cycles.PrefixGeometry.strict_grid
#print axioms QGCT.Cycles.PrefixGeometry.strict_grid
#check QGCT.Cycles.PrefixGeometry.finite_endpoint
#print axioms QGCT.Cycles.PrefixGeometry.finite_endpoint
#check QGCT.Cycles.PrefixGeometry.uniform_iff
#print axioms QGCT.Cycles.PrefixGeometry.uniform_iff
#check QGCT.Cycles.PrefixGeometry.selected_PPoly
#print axioms QGCT.Cycles.PrefixGeometry.selected_PPoly
#check QGCT.Cycles.PrefixGeometry.maximum_rank
#print axioms QGCT.Cycles.PrefixGeometry.maximum_rank
#check QGCT.Cycles.PrefixGeometry.maximal_endpoint
#print axioms QGCT.Cycles.PrefixGeometry.maximal_endpoint

-- A SAT subcube and its limit for shared circuits
#check QGCT.Quantum.SatTrace.sat_iff
#print axioms QGCT.Quantum.SatTrace.sat_iff
#check QGCT.Quantum.SatTrace.visible_layout
#print axioms QGCT.Quantum.SatTrace.visible_layout
#check QGCT.Quantum.SatTrace.word_mix
#print axioms QGCT.Quantum.SatTrace.word_mix
#check QGCT.Quantum.SatTrace.cover_bound
#print axioms QGCT.Quantum.SatTrace.cover_bound
#check QGCT.Quantum.SatTrace.rank_sum
#print axioms QGCT.Quantum.SatTrace.rank_sum
#check QGCT.Quantum.SatTrace.adaptive_rank
#print axioms QGCT.Quantum.SatTrace.adaptive_rank
#check QGCT.Quantum.SatTrace.simultaneous
#print axioms QGCT.Quantum.SatTrace.simultaneous
#check QGCT.Quantum.SatTrace.sparse_divergence
#print axioms QGCT.Quantum.SatTrace.sparse_divergence
#check QGCT.Quantum.SatTrace.dnnf_divergence
#print axioms QGCT.Quantum.SatTrace.dnnf_divergence
#check QGCT.Quantum.SatTrace.degree_refined
#print axioms QGCT.Quantum.SatTrace.degree_refined
#check QGCT.Quantum.SatTrace.degree_divergence
#print axioms QGCT.Quantum.SatTrace.degree_divergence
#check QGCT.Quantum.SatTrace.wire_divergence
#print axioms QGCT.Quantum.SatTrace.wire_divergence
#check QGCT.Quantum.SatTrace.shadow_small
#print axioms QGCT.Quantum.SatTrace.shadow_small
#check QGCT.Quantum.SatTrace.barrier
#print axioms QGCT.Quantum.SatTrace.barrier
#check QGCT.Quantum.SatTrace.subcube_barrier
#print axioms QGCT.Quantum.SatTrace.subcube_barrier

-- Exact readouts and rank of every sharp sampling test
#check QGCT.Contrast.push_rank
#print axioms QGCT.Contrast.push_rank
#check QGCT.Contrast.push_law
#print axioms QGCT.Contrast.push_law
#check QGCT.Contrast.order_rank
#print axioms QGCT.Contrast.order_rank
#check QGCT.Contrast.Reads.rank
#print axioms QGCT.Contrast.Reads.rank
#check QGCT.Contrast.Reads.budget
#print axioms QGCT.Contrast.Reads.budget
#check QGCT.Contrast.Reads.l1_eq
#print axioms QGCT.Contrast.Reads.l1_eq
#check QGCT.Contrast.Reads.mse_eq
#print axioms QGCT.Contrast.Reads.mse_eq
#check QGCT.Contrast.identified
#print axioms QGCT.Contrast.identified
#check QGCT.Contrast.lift_joint
#print axioms QGCT.Contrast.lift_joint
#check QGCT.Contrast.test_rank
#print axioms QGCT.Contrast.test_rank
#check QGCT.Contrast.test_budget
#print axioms QGCT.Contrast.test_budget

-- Local tests on the actual binary SAT encoding
#check QGCT.Deletion.erase_clause
#print axioms QGCT.Deletion.erase_clause
#check QGCT.Deletion.erase_literal
#print axioms QGCT.Deletion.erase_literal
#check QGCT.Deletion.split_at
#print axioms QGCT.Deletion.split_at
#check QGCT.Deletion.Split.correct
#print axioms QGCT.Deletion.Split.correct
#check QGCT.Deletion.Thin.correct
#print axioms QGCT.Deletion.Thin.correct
#check QGCT.Deletion.shortest
#print axioms QGCT.Deletion.shortest
#check QGCT.Deletion.propagate
#print axioms QGCT.Deletion.propagate
#check QGCT.Deletion.exact_at
#print axioms QGCT.Deletion.exact_at
#check QGCT.Deletion.hit_iff
#print axioms QGCT.Deletion.hit_iff
#check QGCT.Deletion.cutoff_test
#print axioms QGCT.Deletion.cutoff_test
#check QGCT.Deletion.per_index
#print axioms QGCT.Deletion.per_index
#check QGCT.Deletion.finite_hit
#print axioms QGCT.Deletion.finite_hit
#check QGCT.Deletion.fresh
#print axioms QGCT.Deletion.fresh
#check QGCT.Deletion.Split.region
#print axioms QGCT.Deletion.Split.region
#check QGCT.Deletion.padded
#print axioms QGCT.Deletion.padded
#check QGCT.Deletion.address_injective
#print axioms QGCT.Deletion.address_injective
#check QGCT.Deletion.finite_amplification
#print axioms QGCT.Deletion.finite_amplification
#check QGCT.Deletion.finite_resistance
#print axioms QGCT.Deletion.finite_resistance
#check QGCT.Deletion.vote_time
#print axioms QGCT.Deletion.vote_time
#check QGCT.Deletion.many_wrong
#print axioms QGCT.Deletion.many_wrong
#check QGCT.Deletion.abundant
#print axioms QGCT.Deletion.abundant
#check QGCT.Deletion.large_layer
#print axioms QGCT.Deletion.large_layer
#check QGCT.Deletion.parallel_lower
#print axioms QGCT.Deletion.parallel_lower
#check QGCT.Deletion.fixed_lengths
#print axioms QGCT.Deletion.fixed_lengths
#check QGCT.Deletion.removes_iff
#print axioms QGCT.Deletion.removes_iff
#check QGCT.Deletion.splits_iff
#print axioms QGCT.Deletion.splits_iff
#check QGCT.Deletion.conflict_iff
#print axioms QGCT.Deletion.conflict_iff
#check QGCT.Deletion.refutes
#print axioms QGCT.Deletion.refutes
#check QGCT.Deletion.executable
#print axioms QGCT.Deletion.executable
#check QGCT.Deletion.first_conflicts
#print axioms QGCT.Deletion.first_conflicts
#check QGCT.Deletion.Covered.correct
#print axioms QGCT.Deletion.Covered.correct
#check QGCT.Deletion.chosen
#print axioms QGCT.Deletion.chosen
#check QGCT.Deletion.accepts_correct
#print axioms QGCT.Deletion.accepts_correct

-- Bounded descriptions and time on a sequential input
#check QGCT.Catalog.Split.Census.program_card
#print axioms QGCT.Catalog.Split.Census.program_card
#check QGCT.Catalog.Split.Census.real_catalog
#print axioms QGCT.Catalog.Split.Census.real_catalog
#check QGCT.Catalog.Split.Census.one_word
#print axioms QGCT.Catalog.Split.Census.one_word
#check QGCT.Catalog.Split.Rows.time
#print axioms QGCT.Catalog.Split.Rows.time
#check QGCT.Catalog.Split.Rows.sandwich
#print axioms QGCT.Catalog.Split.Rows.sandwich
#check QGCT.Catalog.Split.Rows.simultaneous
#print axioms QGCT.Catalog.Split.Rows.simultaneous
#check QGCT.Catalog.Split.Rows.companions
#print axioms QGCT.Catalog.Split.Rows.companions
#check QGCT.Catalog.Split.Rows.every_length
#print axioms QGCT.Catalog.Split.Rows.every_length

-- Arithmetic at half width, restrictions and interpolation
#check QGCT.Cycles.PrefixGeometry.Frame.half_frob
#print axioms QGCT.Cycles.PrefixGeometry.Frame.half_frob
#check QGCT.Cycles.PrefixGeometry.Frame.half_strict_grid
#print axioms QGCT.Cycles.PrefixGeometry.Frame.half_strict_grid
#check QGCT.Cycles.PrefixGeometry.Frame.complete
#print axioms QGCT.Cycles.PrefixGeometry.Frame.complete
#check QGCT.Cycles.PrefixGeometry.Frame.injective_basis
#print axioms QGCT.Cycles.PrefixGeometry.Frame.injective_basis
#check QGCT.Cycles.PrefixGeometry.Degree.window_diverges
#print axioms QGCT.Cycles.PrefixGeometry.Degree.window_diverges
#check QGCT.Cycles.PrefixGeometry.Degree.fixed_poly_pair
#print axioms QGCT.Cycles.PrefixGeometry.Degree.fixed_poly_pair
#check QGCT.Cycles.PrefixGeometry.Anchor.compare_complete
#print axioms QGCT.Cycles.PrefixGeometry.Anchor.compare_complete
#check QGCT.Cycles.PrefixGeometry.Anchor.degree_obstruction
#print axioms QGCT.Cycles.PrefixGeometry.Anchor.degree_obstruction
#check QGCT.Cycles.PrefixGeometry.Anchor.divergence
#print axioms QGCT.Cycles.PrefixGeometry.Anchor.divergence
#check QGCT.Cycles.PrefixGeometry.Anchor.reference_bounded
#print axioms QGCT.Cycles.PrefixGeometry.Anchor.reference_bounded

-- Entropy and gate reuse on the binary SAT language
#check QGCT.Quantum.SatFlow.instance_iff
#print axioms QGCT.Quantum.SatFlow.instance_iff
#check QGCT.Quantum.SatFlow.dense_projection
#print axioms QGCT.Quantum.SatFlow.dense_projection
#check QGCT.Quantum.SatFlow.sat_local
#print axioms QGCT.Quantum.SatFlow.sat_local
#check QGCT.Quantum.SatFlow.sat_live
#print axioms QGCT.Quantum.SatFlow.sat_live
#check QGCT.Quantum.SatFlow.sat_linear_entropy
#print axioms QGCT.Quantum.SatFlow.sat_linear_entropy
#check QGCT.Quantum.SatFlow.sat_code
#print axioms QGCT.Quantum.SatFlow.sat_code
#check QGCT.Quantum.SatFlow.sat_asymmetry
#print axioms QGCT.Quantum.SatFlow.sat_asymmetry
#check QGCT.Quantum.SatFlow.permutation_gates
#print axioms QGCT.Quantum.SatFlow.permutation_gates
#check QGCT.Quantum.SatFlow.sat_columns
#print axioms QGCT.Quantum.SatFlow.sat_columns
#check QGCT.Quantum.SatFlow.sat_permutation
#print axioms QGCT.Quantum.SatFlow.sat_permutation

-- Typical inputs under local SAT checks
#check QGCT.Deletion.blindness
#print axioms QGCT.Deletion.blindness
#check QGCT.Deletion.sparse_sat
#print axioms QGCT.Deletion.sparse_sat
#check QGCT.Deletion.guarded_exact
#print axioms QGCT.Deletion.guarded_exact
#check QGCT.Deletion.calibration
#print axioms QGCT.Deletion.calibration
#check QGCT.Deletion.cheap_pass
#print axioms QGCT.Deletion.cheap_pass
#check QGCT.Deletion.refutes_alarm
#print axioms QGCT.Deletion.refutes_alarm
#check QGCT.Deletion.alarm_iff
#print axioms QGCT.Deletion.alarm_iff

-- Disjoint witness registers with an efficient public test
#check QGCT.Sight.publicTest
#print axioms QGCT.Sight.publicTest
#check QGCT.Sight.size_bounds
#print axioms QGCT.Sight.size_bounds
#check QGCT.Sight.actual
#print axioms QGCT.Sight.actual
#check QGCT.Sight.disjoint
#print axioms QGCT.Sight.disjoint
#check QGCT.Sight.accepted
#print axioms QGCT.Sight.accepted
#check QGCT.Sight.rejected
#print axioms QGCT.Sight.rejected
#check QGCT.Sight.born
#print axioms QGCT.Sight.born
#check QGCT.Sight.dark
#print axioms QGCT.Sight.dark
#check QGCT.Sight.obstruction
#print axioms QGCT.Sight.obstruction
#check QGCT.Sight.hidden
#print axioms QGCT.Sight.hidden

-- Classical labels with arbitrary coherent witness queries
#check QGCT.Relay.fresh
#print axioms QGCT.Relay.fresh
#check QGCT.Relay.tag_sat
#print axioms QGCT.Relay.tag_sat
#check QGCT.Relay.tag_disjoint
#print axioms QGCT.Relay.tag_disjoint
#check QGCT.Relay.tag_length
#print axioms QGCT.Relay.tag_length
#check QGCT.Relay.tag_time
#print axioms QGCT.Relay.tag_time
#check QGCT.Relay.probe_time
#print axioms QGCT.Relay.probe_time
#check QGCT.Relay.many
#print axioms QGCT.Relay.many
#check QGCT.Relay.abundant
#print axioms QGCT.Relay.abundant
#check QGCT.Relay.clouds
#print axioms QGCT.Relay.clouds
#check QGCT.Relay.Cloud.energy
#print axioms QGCT.Relay.Cloud.energy
#check QGCT.Relay.Cloud.bound
#print axioms QGCT.Relay.Cloud.bound
#check QGCT.Relay.no_assistance
#print axioms QGCT.Relay.no_assistance
#check QGCT.Relay.zero_query
#print axioms QGCT.Relay.zero_query
#check QGCT.Relay.equality_iff
#print axioms QGCT.Relay.equality_iff
#check QGCT.Relay.separation_iff
#print axioms QGCT.Relay.separation_iff

-- Private coins and nondeterministic inputs
#check QGCT.Catalog.Split.Parity.distribution
#print axioms QGCT.Catalog.Split.Parity.distribution
#check QGCT.Catalog.Split.Coins.distribution
#print axioms QGCT.Catalog.Split.Coins.distribution
#check QGCT.Catalog.Split.Coins.required
#print axioms QGCT.Catalog.Split.Coins.required
#check QGCT.Catalog.Split.Witness.verifier
#print axioms QGCT.Catalog.Split.Witness.verifier
#check QGCT.Catalog.Split.Witness.required
#print axioms QGCT.Catalog.Split.Witness.required
#check QGCT.Catalog.Split.Paths.required
#print axioms QGCT.Catalog.Split.Paths.required
#check QGCT.Catalog.Split.Paths.unsat_littleO
#print axioms QGCT.Catalog.Split.Paths.unsat_littleO

-- Resource bounds on quantum wire access
#check QGCT.Quantum.SatWeave.sat_sparse
#print axioms QGCT.Quantum.SatWeave.sat_sparse
#check QGCT.Quantum.SatWeave.sat_typical
#print axioms QGCT.Quantum.SatWeave.sat_typical
#check QGCT.Quantum.SatNeighbor.wire_entropy
#print axioms QGCT.Quantum.SatNeighbor.wire_entropy
#check QGCT.Quantum.SatNeighbor.sat_wires
#print axioms QGCT.Quantum.SatNeighbor.sat_wires
#check QGCT.Quantum.SatNeighbor.sat_resource
#print axioms QGCT.Quantum.SatNeighbor.sat_resource

-- Orientation of arithmetic data on a public promise
#check QGCT.Cycles.PrefixGeometry.Orientation.extension_barrier
#print axioms QGCT.Cycles.PrefixGeometry.Orientation.extension_barrier
#check QGCT.Cycles.PrefixGeometry.Orientation.Realizes.rank_limit
#print axioms QGCT.Cycles.PrefixGeometry.Orientation.Realizes.rank_limit
#check QGCT.Cycles.PrefixGeometry.Orientation.polynomial_side
#print axioms QGCT.Cycles.PrefixGeometry.Orientation.polynomial_side
#check QGCT.Cycles.PrefixGeometry.Orientation.complete_side
#print axioms QGCT.Cycles.PrefixGeometry.Orientation.complete_side
#check QGCT.Cycles.PrefixGeometry.Orientation.intermediate_side
#print axioms QGCT.Cycles.PrefixGeometry.Orientation.intermediate_side

-- Boundary reconstruction and the erased Gram profile
#check QGCT.Holography.extend_iff
#print axioms QGCT.Holography.extend_iff
#check QGCT.Holography.recovery_iff
#print axioms QGCT.Holography.recovery_iff
#check QGCT.Holography.Labels.permitted
#print axioms QGCT.Holography.Labels.permitted
#check QGCT.Holography.Labels.area
#print axioms QGCT.Holography.Labels.area
#check QGCT.Holography.probe_hermitian
#print axioms QGCT.Holography.probe_hermitian
#check QGCT.Holography.probe_trace
#print axioms QGCT.Holography.probe_trace
#check QGCT.Holography.probe_idem
#print axioms QGCT.Holography.probe_idem
#check QGCT.Holography.all_iff
#print axioms QGCT.Holography.all_iff
#check QGCT.Holography.Encodes.dimension
#print axioms QGCT.Holography.Encodes.dimension
#check QGCT.Holography.Encodes.split_price
#print axioms QGCT.Holography.Encodes.split_price

-- Joint spectra and exact reconstruction of arithmetic operators
#check QGCT.Joint.cloud_width
#print axioms QGCT.Joint.cloud_width
#check QGCT.Joint.bounded_iff
#print axioms QGCT.Joint.bounded_iff
#check QGCT.Joint.unbounded_iff
#print axioms QGCT.Joint.unbounded_iff
#check QGCT.Joint.rank_incidence
#print axioms QGCT.Joint.rank_incidence
#check QGCT.Joint.intertwines
#print axioms QGCT.Joint.intertwines
#check QGCT.Joint.identity_iff
#print axioms QGCT.Joint.identity_iff
#check QGCT.Joint.local_iff
#print axioms QGCT.Joint.local_iff
#check QGCT.Joint.fits_iff
#print axioms QGCT.Joint.fits_iff
#check QGCT.Joint.parity
#print axioms QGCT.Joint.parity
#check QGCT.Joint.minimum
#print axioms QGCT.Joint.minimum
#check QGCT.Joint.complementary
#print axioms QGCT.Joint.complementary
#check QGCT.Joint.transfer
#print axioms QGCT.Joint.transfer
#check QGCT.Joint.equality
#print axioms QGCT.Joint.equality

-- Exact distortion law on a tensor cut
#check QGCT.Resilience.project
#print axioms QGCT.Resilience.project
#check QGCT.Resilience.parseval
#print axioms QGCT.Resilience.parseval
#check QGCT.Resilience.capacity
#print axioms QGCT.Resilience.capacity
#check QGCT.Resilience.best
#print axioms QGCT.Resilience.best
#check QGCT.Resilience.rank_record
#print axioms QGCT.Resilience.rank_record
#check QGCT.Resilience.realizes
#print axioms QGCT.Resilience.realizes
#check QGCT.Resilience.necessary
#print axioms QGCT.Resilience.necessary
#check QGCT.Resilience.attain
#print axioms QGCT.Resilience.attain
#check QGCT.Resilience.price
#print axioms QGCT.Resilience.price
#check QGCT.Resilience.no_signal
#print axioms QGCT.Resilience.no_signal

-- Sparse products and the cost of exact cancellation
#check QGCT.Resilience.halves
#print axioms QGCT.Resilience.halves
#check QGCT.Resilience.design
#print axioms QGCT.Resilience.design
#check QGCT.Resilience.balanced_design
#print axioms QGCT.Resilience.balanced_design
#check QGCT.Resilience.uniform
#print axioms QGCT.Resilience.uniform
#check QGCT.Resilience.quadratic
#print axioms QGCT.Resilience.quadratic

-- Approximation and the inverse polynomial threshold
#check QGCT.Joint.approximate
#print axioms QGCT.Joint.approximate
#check QGCT.Joint.free_even
#print axioms QGCT.Joint.free_even
#check QGCT.Joint.free_erasure
#print axioms QGCT.Joint.free_erasure
#check QGCT.Joint.robust
#print axioms QGCT.Joint.robust
#check QGCT.Joint.sharp
#print axioms QGCT.Joint.sharp
#check QGCT.Joint.cheap
#print axioms QGCT.Joint.cheap
#check QGCT.Joint.compressed
#print axioms QGCT.Joint.compressed

-- Nondeterministic resources for positive SAT instances
#check QGCT.Catalog.Split.Paths.direct
#print axioms QGCT.Catalog.Split.Paths.direct
#check QGCT.Catalog.Split.Paths.nondeterministic
#print axioms QGCT.Catalog.Split.Paths.nondeterministic
#check QGCT.Catalog.Split.Paths.sat_required
#print axioms QGCT.Catalog.Split.Paths.sat_required
#check QGCT.Catalog.Split.Paths.sat_littleO
#print axioms QGCT.Catalog.Split.Paths.sat_littleO

-- Correlations in selected shared gates
#check QGCT.Quantum.SatCorrelation.shared_multiple
#print axioms QGCT.Quantum.SatCorrelation.shared_multiple
#check QGCT.Quantum.SatCorrelation.sat_queries
#print axioms QGCT.Quantum.SatCorrelation.sat_queries
#check QGCT.Quantum.SatCorrelation.Layout.pressure
#print axioms QGCT.Quantum.SatCorrelation.Layout.pressure
#check QGCT.Quantum.SatCorrelation.Layout.shared_symmetry
#print axioms QGCT.Quantum.SatCorrelation.Layout.shared_symmetry
#check QGCT.Quantum.SatCorrelation.sat_comparison
#print axioms QGCT.Quantum.SatCorrelation.sat_comparison

-- Raw measurement order and disjoint witnesses
#check QGCT.Cycles.CloudGeometry.Threshold.large
#print axioms QGCT.Cycles.CloudGeometry.Threshold.large
#check QGCT.Cycles.CloudGeometry.assisted_degree
#print axioms QGCT.Cycles.CloudGeometry.assisted_degree
#check QGCT.Cycles.CloudGeometry.support_degree_iff
#print axioms QGCT.Cycles.CloudGeometry.support_degree_iff
#check QGCT.Cycles.CloudGeometry.reflection_iff
#print axioms QGCT.Cycles.CloudGeometry.reflection_iff
#check QGCT.Cycles.CloudGeometry.sharp_clouds
#print axioms QGCT.Cycles.CloudGeometry.sharp_clouds
#check QGCT.Cycles.CloudGeometry.reflection_rate
#print axioms QGCT.Cycles.CloudGeometry.reflection_rate
#check QGCT.Cycles.CloudGeometry.support_rate
#print axioms QGCT.Cycles.CloudGeometry.support_rate
#check QGCT.Cycles.CloudGeometry.necessary_order
#print axioms QGCT.Cycles.CloudGeometry.necessary_order

-- Consistency on clause-deletion tests
#check QGCT.Consistency.Width.calibrated_iff
#print axioms QGCT.Consistency.Width.calibrated_iff
#check QGCT.Consistency.Width.exact_iff
#print axioms QGCT.Consistency.Width.exact_iff
#check QGCT.Consistency.Panel.Scene.universal
#print axioms QGCT.Consistency.Panel.Scene.universal
#check QGCT.Consistency.Panel.Scene.branches
#print axioms QGCT.Consistency.Panel.Scene.branches
#check QGCT.Consistency.Frame.indexed
#print axioms QGCT.Consistency.Frame.indexed
#check QGCT.Consistency.Frame.raw_indexed
#print axioms QGCT.Consistency.Frame.raw_indexed

-- Simultaneous query and tensor prices
#check QGCT.Joint.retained
#print axioms QGCT.Joint.retained
#check QGCT.Joint.pressure
#print axioms QGCT.Joint.pressure
#check QGCT.Joint.sequential
#print axioms QGCT.Joint.sequential
#check QGCT.Joint.via_support
#print axioms QGCT.Joint.via_support
#check QGCT.Joint.via_scores
#print axioms QGCT.Joint.via_scores

-- Preserving a parity header through ternary cuts
#check QGCT.Anchors.truth
#print axioms QGCT.Anchors.truth
#check QGCT.Anchors.source_size
#print axioms QGCT.Anchors.source_size
#check QGCT.Anchors.head_regular
#print axioms QGCT.Anchors.head_regular
#check QGCT.Anchors.tail_regular
#print axioms QGCT.Anchors.tail_regular
#check QGCT.Anchors.twins
#print axioms QGCT.Anchors.twins
#check QGCT.Anchors.collision
#print axioms QGCT.Anchors.collision
#check QGCT.Anchors.bundle
#print axioms QGCT.Anchors.bundle
#check QGCT.Anchors.ordered_prefix
#print axioms QGCT.Anchors.ordered_prefix
#check QGCT.Anchors.Bundle.count
#print axioms QGCT.Anchors.Bundle.count
#check QGCT.Anchors.Bundle.failure
#print axioms QGCT.Anchors.Bundle.failure
#check QGCT.Anchors.imposed
#print axioms QGCT.Anchors.imposed
#check QGCT.Anchors.pairwise
#print axioms QGCT.Anchors.pairwise
#check QGCT.Anchors.stable
#print axioms QGCT.Anchors.stable

-- Two controls with the same ternary body
#check QGCT.Triples.low
#print axioms QGCT.Triples.low
#check QGCT.Triples.middle
#print axioms QGCT.Triples.middle
#check QGCT.Triples.high
#print axioms QGCT.Triples.high
#check QGCT.Triples.reg_start
#print axioms QGCT.Triples.reg_start
#check QGCT.Triples.reg_tail
#print axioms QGCT.Triples.reg_tail
#check QGCT.Triples.word_length
#print axioms QGCT.Triples.word_length
#check QGCT.Triples.span_upper
#print axioms QGCT.Triples.span_upper
#check QGCT.Triples.word_time
#print axioms QGCT.Triples.word_time
#check QGCT.Triples.permanent
#print axioms QGCT.Triples.permanent
#check QGCT.Triples.disjoint
#print axioms QGCT.Triples.disjoint
#check QGCT.Triples.Front.low
#print axioms QGCT.Triples.Front.low
#check QGCT.Triples.Front.middle
#print axioms QGCT.Triples.Front.middle
#check QGCT.Triples.Front.high
#print axioms QGCT.Triples.Front.high
#check QGCT.Triples.Front.location
#print axioms QGCT.Triples.Front.location
#check QGCT.Triples.Front.located
#print axioms QGCT.Triples.Front.located
#check QGCT.Triples.Front.disjoint
#print axioms QGCT.Triples.Front.disjoint

-- Three fixed bit positions
#check QGCT.Triples.bit_time
#print axioms QGCT.Triples.bit_time
#check QGCT.Triples.bit_proper
#print axioms QGCT.Triples.bit_proper
#check QGCT.Triples.Shift.balanced
#print axioms QGCT.Triples.Shift.balanced
#check QGCT.Triples.Shift.two
#print axioms QGCT.Triples.Shift.two
#check QGCT.Triples.escape
#print axioms QGCT.Triples.escape
#check QGCT.Triples.extract_slice
#print axioms QGCT.Triples.extract_slice
#check QGCT.Triples.abundant
#print axioms QGCT.Triples.abundant
#check QGCT.Triples.Slice.fixed
#print axioms QGCT.Triples.Slice.fixed
#check QGCT.Triples.three_sites
#print axioms QGCT.Triples.three_sites
#check QGCT.Triples.minimal
#print axioms QGCT.Triples.minimal

-- One family for all lower bounds
#check QGCT.Triples.Slice.spared
#print axioms QGCT.Triples.Slice.spared
#check QGCT.Triples.Slice.clean_many
#print axioms QGCT.Triples.Slice.clean_many
#check QGCT.Triples.Slice.faults
#print axioms QGCT.Triples.Slice.faults
#check QGCT.Triples.Slice.stable
#print axioms QGCT.Triples.Slice.stable
#check QGCT.Triples.robust_of_slice
#print axioms QGCT.Triples.robust_of_slice
#check QGCT.Triples.transfer
#print axioms QGCT.Triples.transfer

-- Arbitrary full input preprocessing
#check QGCT.Consistency.Locks.additive
#print axioms QGCT.Consistency.Locks.additive
#check QGCT.Consistency.Locks.required
#print axioms QGCT.Consistency.Locks.required
#check QGCT.Consistency.Locks.littleO
#print axioms QGCT.Consistency.Locks.littleO
#check QGCT.Consistency.Locks.Master.projection_or_cloud
#print axioms QGCT.Consistency.Locks.Master.projection_or_cloud
#check QGCT.Consistency.Locks.Master.gate_or_cloud
#print axioms QGCT.Consistency.Locks.Master.gate_or_cloud
#check QGCT.Consistency.Locks.Master.transfer
#print axioms QGCT.Consistency.Locks.Master.transfer
#check QGCT.Consistency.Locks.Master.nonuniform
#print axioms QGCT.Consistency.Locks.Master.nonuniform
#check QGCT.Consistency.Locks.Master.cloud_iff
#print axioms QGCT.Consistency.Locks.Master.cloud_iff

-- A lower bound for shared Boolean circuits
#check QGCT.Consistency.Locks.Window.dichotomy
#print axioms QGCT.Consistency.Locks.Window.dichotomy
#check QGCT.Consistency.Locks.Window.sat_gates
#print axioms QGCT.Consistency.Locks.Window.sat_gates
#check QGCT.Consistency.Locks.Window.catalog_floor
#print axioms QGCT.Consistency.Locks.Window.catalog_floor
#check QGCT.Consistency.Locks.Window.full
#print axioms QGCT.Consistency.Locks.Window.full
#check QGCT.Consistency.Locks.Window.required
#print axioms QGCT.Consistency.Locks.Window.required

-- Parallel measurements in the Boolean cube
#check QGCT.Cycles.CloudGeometry.large_deficit
#print axioms QGCT.Cycles.CloudGeometry.large_deficit
#check QGCT.Cycles.CloudGeometry.deficit_obstruction
#print axioms QGCT.Cycles.CloudGeometry.deficit_obstruction
#check QGCT.Cycles.CloudGeometry.hard_rows
#print axioms QGCT.Cycles.CloudGeometry.hard_rows
#check QGCT.Cycles.CloudGeometry.PolynomialPanel.Compact.uniform_pairs
#print axioms QGCT.Cycles.CloudGeometry.PolynomialPanel.Compact.uniform_pairs
#check QGCT.Cycles.CloudGeometry.PolynomialPanel.Compact.assisted_sign
#print axioms QGCT.Cycles.CloudGeometry.PolynomialPanel.Compact.assisted_sign
#check QGCT.Cycles.CloudGeometry.PolynomialPanel.Compact.sign_clouds
#print axioms QGCT.Cycles.CloudGeometry.PolynomialPanel.Compact.sign_clouds

-- Restriction of suffixes
#check QGCT.Cycles.CloudGeometry.Suffix.guarantee
#print axioms QGCT.Cycles.CloudGeometry.Suffix.guarantee
#check QGCT.Cycles.CloudGeometry.Suffix.required
#print axioms QGCT.Cycles.CloudGeometry.Suffix.required
#check QGCT.Cycles.CloudGeometry.Suffix.sharp_restrictions
#print axioms QGCT.Cycles.CloudGeometry.Suffix.sharp_restrictions
#check QGCT.Cycles.CloudGeometry.Suffix.minimax
#print axioms QGCT.Cycles.CloudGeometry.Suffix.minimax

-- Conditioning, retrieval and adaptive access
#check QGCT.Quantum.SatConditional.sat_causal
#print axioms QGCT.Quantum.SatConditional.sat_causal
#check QGCT.Quantum.SatRetrieval.sat_shatter
#print axioms QGCT.Quantum.SatRetrieval.sat_shatter
#check QGCT.Quantum.SatRetrieval.deletion
#print axioms QGCT.Quantum.SatRetrieval.deletion
#check QGCT.Quantum.SatAdaptive.sat_memory
#print axioms QGCT.Quantum.SatAdaptive.sat_memory
#check QGCT.Quantum.SatReuse.sat_limits
#print axioms QGCT.Quantum.SatReuse.sat_limits
#check QGCT.Quantum.SatReuse.sat_binary
#print axioms QGCT.Quantum.SatReuse.sat_binary
#check QGCT.Quantum.SatReuse.unbounded
#print axioms QGCT.Quantum.SatReuse.unbounded

-- The signature of two swapped bits
#check QGCT.Swap.middle
#print axioms QGCT.Swap.middle
#check QGCT.Swap.high
#print axioms QGCT.Swap.high
#check QGCT.Swap.low
#print axioms QGCT.Swap.low
#check QGCT.Swap.reading
#print axioms QGCT.Swap.reading
#check QGCT.Swap.cancel
#print axioms QGCT.Swap.cancel
#check QGCT.Swap.error_bound
#print axioms QGCT.Swap.error_bound
#check QGCT.Swap.pair
#print axioms QGCT.Swap.pair
#check QGCT.Swap.transfer
#print axioms QGCT.Swap.transfer
#check QGCT.Swap.necessary
#print axioms QGCT.Swap.necessary
#check QGCT.Swap.sat_order
#print axioms QGCT.Swap.sat_order
#check QGCT.Swap.estimate
#print axioms QGCT.Swap.estimate
#check QGCT.Swap.plenty
#print axioms QGCT.Swap.plenty
#check QGCT.Swap.assisted
#print axioms QGCT.Swap.assisted
#check QGCT.Swap.full_ball
#print axioms QGCT.Swap.full_ball

-- Exact order with one arbitrary common flip
#check QGCT.Swap.cut
#print axioms QGCT.Swap.cut
#check QGCT.Swap.prediction
#print axioms QGCT.Swap.prediction
#check QGCT.Swap.common
#print axioms QGCT.Swap.common
#check QGCT.Swap.valid
#print axioms QGCT.Swap.valid
#check QGCT.Swap.many
#print axioms QGCT.Swap.many
#check QGCT.Swap.required
#print axioms QGCT.Swap.required
#check QGCT.Swap.coordinate
#print axioms QGCT.Swap.coordinate
#check QGCT.Swap.attain
#print axioms QGCT.Swap.attain
#check QGCT.Swap.optimal
#print axioms QGCT.Swap.optimal
#check QGCT.Swap.sharp
#print axioms QGCT.Swap.sharp
#check QGCT.Swap.free_order
#print axioms QGCT.Swap.free_order
#check QGCT.Swap.sat_degree
#print axioms QGCT.Swap.sat_degree
#check QGCT.Swap.optimal_transfer
#print axioms QGCT.Swap.optimal_transfer
#check QGCT.Swap.across
#print axioms QGCT.Swap.across
#check QGCT.Swap.robust_cloud
#print axioms QGCT.Swap.robust_cloud
#check QGCT.Swap.necessary_queries
#print axioms QGCT.Swap.necessary_queries
#check QGCT.Swap.assisted_cost
#print axioms QGCT.Swap.assisted_cost

-- Simultaneous elimination in disjoint input neighborhoods
#check QGCT.Consistency.Fragment.fixed_tag
#print axioms QGCT.Consistency.Fragment.fixed_tag
#check QGCT.Consistency.Fragment.sat_floor
#print axioms QGCT.Consistency.Fragment.sat_floor
#check QGCT.Consistency.Fragment.sat_gates
#print axioms QGCT.Consistency.Fragment.sat_gates
#check QGCT.Consistency.Fragment.robust
#print axioms QGCT.Consistency.Fragment.robust
#check QGCT.Consistency.Fragment.simultaneous
#print axioms QGCT.Consistency.Fragment.simultaneous
#check QGCT.Consistency.Fragment.indexed
#print axioms QGCT.Consistency.Fragment.indexed

-- Uniform gate recovery with extra advice
#check QGCT.Quantum.SatAdvice.deletion
#print axioms QGCT.Quantum.SatAdvice.deletion
#check QGCT.Quantum.SatAdvice.sat_advice
#print axioms QGCT.Quantum.SatAdvice.sat_advice

-- Paired suffixes
#check QGCT.Cycles.CloudGeometry.Suffix.Control.many_pairs
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Control.many_pairs
#check QGCT.Cycles.CloudGeometry.Suffix.Control.Square.many_twins
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Control.Square.many_twins

-- Cut reports for a two-way head with a fixed deadline
#check QGCT.Transit.Reader.exit
#print axioms QGCT.Transit.Reader.exit
#check QGCT.Transit.Reader.suffix
#print axioms QGCT.Transit.Reader.suffix
#check QGCT.Transit.Reader.different
#print axioms QGCT.Transit.Reader.different
#check QGCT.Transit.Reader.ceiling
#print axioms QGCT.Transit.Reader.ceiling
#check QGCT.Transit.Reader.errors
#print axioms QGCT.Transit.Reader.errors
#check QGCT.Transit.Reader.shorten
#print axioms QGCT.Transit.Reader.shorten
#check QGCT.Transit.Reader.splice
#print axioms QGCT.Transit.Reader.splice
#check QGCT.Transit.Reader.limit
#print axioms QGCT.Transit.Reader.limit

-- The tape projection and the reuse obstruction
#check QGCT.Transit.simulate_exact
#print axioms QGCT.Transit.simulate_exact
#check QGCT.Transit.states
#print axioms QGCT.Transit.states
#check QGCT.Transit.finite
#print axioms QGCT.Transit.finite
#check QGCT.Transit.eventual
#print axioms QGCT.Transit.eventual
#check QGCT.Transit.fails
#print axioms QGCT.Transit.fails
#check QGCT.Transit.saturated
#print axioms QGCT.Transit.saturated

-- The fourth threshold and the failure horizon
#check QGCT.Fourth.through_four
#print axioms QGCT.Fourth.through_four
#check QGCT.Fourth.all_ops
#print axioms QGCT.Fourth.all_ops
#check QGCT.Fourth.item
#print axioms QGCT.Fourth.item
#check QGCT.Fourth.headers
#print axioms QGCT.Fourth.headers
#check QGCT.Fourth.ceiling
#print axioms QGCT.Fourth.ceiling
#check QGCT.Fourth.crossing
#print axioms QGCT.Fourth.crossing
#check QGCT.Fourth.narrow
#print axioms QGCT.Fourth.narrow
#check QGCT.Fourth.forced_singleton
#print axioms QGCT.Fourth.forced_singleton
#check QGCT.Fourth.failure
#print axioms QGCT.Fourth.failure
#check QGCT.Fourth.divide
#print axioms QGCT.Fourth.divide
#check QGCT.Fourth.excluded
#print axioms QGCT.Fourth.excluded
#check QGCT.Fourth.rank_four
#print axioms QGCT.Fourth.rank_four
#check QGCT.Fourth.eventually_four
#print axioms QGCT.Fourth.eventually_four
#check QGCT.Fourth.few_states
#print axioms QGCT.Fourth.few_states
#check QGCT.Fourth.fails_small
#print axioms QGCT.Fourth.fails_small
#check QGCT.Fourth.finite_catalog
#print axioms QGCT.Fourth.finite_catalog
#check QGCT.Fourth.lower
#print axioms QGCT.Fourth.lower
#check QGCT.Fourth.explicit
#print axioms QGCT.Fourth.explicit

-- Free classical decoding and shared circuits
#check QGCT.Consistency.Signals.fixed_tag
#print axioms QGCT.Consistency.Signals.fixed_tag
#check QGCT.Consistency.Signals.sat_gates
#print axioms QGCT.Consistency.Signals.sat_gates
#check QGCT.Consistency.Signals.tradeoff
#print axioms QGCT.Consistency.Signals.tradeoff
#check QGCT.Consistency.Signals.one_bit
#print axioms QGCT.Consistency.Signals.one_bit
#check QGCT.Consistency.Signals.indexed
#print axioms QGCT.Consistency.Signals.indexed
#check QGCT.Consistency.Signals.nonuniform
#print axioms QGCT.Consistency.Signals.nonuniform
#check QGCT.Consistency.Signals.obstruction
#print axioms QGCT.Consistency.Signals.obstruction
#check QGCT.Consistency.Signals.fiber_iff
#print axioms QGCT.Consistency.Signals.fiber_iff

-- Simultaneous signs on suffixes
#check QGCT.Cycles.CloudGeometry.Suffix.necessary
#print axioms QGCT.Cycles.CloudGeometry.Suffix.necessary
#check QGCT.Cycles.CloudGeometry.Suffix.exact_uniform
#print axioms QGCT.Cycles.CloudGeometry.Suffix.exact_uniform
#check QGCT.Cycles.CloudGeometry.Suffix.sharp_noise
#print axioms QGCT.Cycles.CloudGeometry.Suffix.sharp_noise
#check QGCT.Cycles.CloudGeometry.Suffix.Control.assisted
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Control.assisted
#check QGCT.Cycles.CloudGeometry.Suffix.Control.same_color
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Control.same_color
#check QGCT.Cycles.CloudGeometry.Suffix.Control.Square.stencil_cap
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Control.Square.stencil_cap
#check QGCT.Cycles.CloudGeometry.Suffix.Positions.missing_cloud
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Positions.missing_cloud

-- Recovering contrasts in shared gate values
#check QGCT.Quantum.SatContrast.sat_contrast
#print axioms QGCT.Quantum.SatContrast.sat_contrast

-- Whole columns forced by an accurate quantum relay
#check QGCT.Walsh.value
#print axioms QGCT.Walsh.value
#check QGCT.Walsh.same_names
#print axioms QGCT.Walsh.same_names
#check QGCT.Walsh.exclusive
#print axioms QGCT.Walsh.exclusive
#check QGCT.Walsh.on_column
#print axioms QGCT.Walsh.on_column
#check QGCT.Walsh.pack
#print axioms QGCT.Walsh.pack
#check QGCT.Walsh.crossing
#print axioms QGCT.Walsh.crossing
#check QGCT.Walsh.cap
#print axioms QGCT.Walsh.cap
#check QGCT.Walsh.forced
#print axioms QGCT.Walsh.forced

-- Euclidean approximation and quantum queries on the same table
#check QGCT.Walsh.orthogonal
#print axioms QGCT.Walsh.orthogonal
#check QGCT.Walsh.energy
#print axioms QGCT.Walsh.energy
#check QGCT.Walsh.certificate
#print axioms QGCT.Walsh.certificate
#check QGCT.Walsh.dual
#print axioms QGCT.Walsh.dual
#check QGCT.Walsh.expand
#print axioms QGCT.Walsh.expand
#check QGCT.Walsh.distance
#print axioms QGCT.Walsh.distance
#check QGCT.Walsh.force_cloud
#print axioms QGCT.Walsh.force_cloud
#check QGCT.Walsh.transfer
#print axioms QGCT.Walsh.transfer
#check QGCT.Walsh.rank_bound
#print axioms QGCT.Walsh.rank_bound
#check QGCT.Walsh.defects
#print axioms QGCT.Walsh.defects
#check QGCT.Walsh.Report.disjoint
#print axioms QGCT.Walsh.Report.disjoint
#check QGCT.Walsh.simultaneous
#print axioms QGCT.Walsh.simultaneous
#check QGCT.Walsh.many_reports
#print axioms QGCT.Walsh.many_reports
#check QGCT.Walsh.many_witnesses
#print axioms QGCT.Walsh.many_witnesses
#check QGCT.Walsh.joint
#print axioms QGCT.Walsh.joint

-- Simultaneous dimension and squared norm budgets
#check QGCT.Walsh.price_dual
#print axioms QGCT.Walsh.price_dual
#check QGCT.Walsh.combination
#print axioms QGCT.Walsh.combination
#check QGCT.Walsh.transform
#print axioms QGCT.Walsh.transform
#check QGCT.Walsh.right_orthogonal
#print axioms QGCT.Walsh.right_orthogonal
#check QGCT.Walsh.rank_le
#print axioms QGCT.Walsh.rank_le
#check QGCT.Walsh.budget_le
#print axioms QGCT.Walsh.budget_le
#check QGCT.Walsh.mass_row
#print axioms QGCT.Walsh.mass_row
#check QGCT.Walsh.pairing_row
#print axioms QGCT.Walsh.pairing_row
#check QGCT.Walsh.lower_price
#print axioms QGCT.Walsh.lower_price
#check QGCT.Walsh.loss_exact
#print axioms QGCT.Walsh.loss_exact
#check QGCT.Walsh.attainable
#print axioms QGCT.Walsh.attainable
#check QGCT.Walsh.frontier
#print axioms QGCT.Walsh.frontier
#check QGCT.Walsh.minimum
#print axioms QGCT.Walsh.minimum
#check QGCT.Walsh.scarce
#print axioms QGCT.Walsh.scarce
#check QGCT.Walsh.Scarce.reports
#print axioms QGCT.Walsh.Scarce.reports
#check QGCT.Walsh.Scarce.supports
#print axioms QGCT.Walsh.Scarce.supports
#check QGCT.Walsh.priced
#print axioms QGCT.Walsh.priced
#check QGCT.Walsh.rank_price
#print axioms QGCT.Walsh.rank_price

-- Local bit charges in the raw encoding
#check QGCT.Consistency.LocalBits.fixed_tag
#print axioms QGCT.Consistency.LocalBits.fixed_tag
#check QGCT.Consistency.LocalBits.single
#print axioms QGCT.Consistency.LocalBits.single
#check QGCT.Consistency.LocalBits.sat_charge
#print axioms QGCT.Consistency.LocalBits.sat_charge
#check QGCT.Consistency.LocalBits.sat_gates
#print axioms QGCT.Consistency.LocalBits.sat_gates
#check QGCT.Consistency.LocalBits.exceptions
#print axioms QGCT.Consistency.LocalBits.exceptions
#check QGCT.Consistency.LocalBits.gate_or_queries
#print axioms QGCT.Consistency.LocalBits.gate_or_queries
#check QGCT.Consistency.LocalBits.assisted
#print axioms QGCT.Consistency.LocalBits.assisted
#check QGCT.Consistency.LocalBits.stable
#print axioms QGCT.Consistency.LocalBits.stable
#check QGCT.Consistency.LocalBits.simultaneous
#print axioms QGCT.Consistency.LocalBits.simultaneous
#check QGCT.Consistency.LocalBits.one_index
#print axioms QGCT.Consistency.LocalBits.one_index
#check QGCT.Consistency.LocalBits.indexed
#print axioms QGCT.Consistency.LocalBits.indexed

-- Summed costs when a circuit reuses subcomputations
#check QGCT.Quantum.SatContrast.capacity
#print axioms QGCT.Quantum.SatContrast.capacity
#check QGCT.Quantum.SatTrail.uniform
#print axioms QGCT.Quantum.SatTrail.uniform
#check QGCT.Quantum.SatTrail.sat_trail
#print axioms QGCT.Quantum.SatTrail.sat_trail
#check QGCT.Quantum.SatBand.unresolved
#print axioms QGCT.Quantum.SatBand.unresolved
#check QGCT.Quantum.SatBand.sat_band
#print axioms QGCT.Quantum.SatBand.sat_band

-- Terminal losses and degree bounds
#check QGCT.Cycles.CloudGeometry.Suffix.Census.terminal_bounds
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Census.terminal_bounds
#check QGCT.Cycles.CloudGeometry.Suffix.Census.terminal_minimax
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Census.terminal_minimax
#check QGCT.Cycles.CloudGeometry.Suffix.Census.Interpolate.degree_range
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Census.Interpolate.degree_range
#check QGCT.Cycles.CloudGeometry.Suffix.Census.Marginal.gap_order
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Census.Marginal.gap_order

-- Euclidean factors compressed to the rank
#check QGCT.Factorization.measurement_injective
#print axioms QGCT.Factorization.measurement_injective
#check QGCT.Factorization.observed_rank
#print axioms QGCT.Factorization.observed_rank
#check QGCT.Factorization.compress
#print axioms QGCT.Factorization.compress
#check QGCT.Factorization.Fits.widen
#print axioms QGCT.Factorization.Fits.widen
#check QGCT.Factorization.Fits.rank
#print axioms QGCT.Factorization.Fits.rank
#check QGCT.Factorization.joint_iff
#print axioms QGCT.Factorization.joint_iff
#check QGCT.Factorization.feasible_compact
#print axioms QGCT.Factorization.feasible_compact
#check QGCT.Factorization.minimize
#print axioms QGCT.Factorization.minimize

-- Simultaneous flat projections for real Walsh bases
#check QGCT.Frames.Flat.budget
#print axioms QGCT.Frames.Flat.budget
#check QGCT.Frames.Flat.exact
#print axioms QGCT.Frames.Flat.exact
#check QGCT.Frames.Balanced.minimum
#print axioms QGCT.Frames.Balanced.minimum
#check QGCT.Frames.intertwine
#print axioms QGCT.Frames.intertwine
#check QGCT.Frames.Directions.lift
#print axioms QGCT.Frames.Directions.lift
#check QGCT.Frames.tri_norm
#print axioms QGCT.Frames.tri_norm
#check QGCT.Frames.tri_rotated
#print axioms QGCT.Frames.tri_rotated
#check QGCT.Frames.doublets
#print axioms QGCT.Frames.doublets
#check QGCT.Frames.three_more
#print axioms QGCT.Frames.three_more
#check QGCT.Frames.odd_index
#print axioms QGCT.Frames.odd_index
#check QGCT.Frames.even_index
#print axioms QGCT.Frames.even_index
#check QGCT.Frames.balanced
#print axioms QGCT.Frames.balanced
#check QGCT.Frames.minimum
#print axioms QGCT.Frames.minimum

-- Sharpness obstruction at the two extreme ranks
#check QGCT.Frames.touching
#print axioms QGCT.Frames.touching
#check QGCT.Frames.Tangent.full
#print axioms QGCT.Frames.Tangent.full
#check QGCT.Frames.necessary
#print axioms QGCT.Frames.necessary
#check QGCT.Frames.variation
#print axioms QGCT.Frames.variation
#check QGCT.Frames.Tangent.perpendicular
#print axioms QGCT.Frames.Tangent.perpendicular
#check QGCT.Frames.Tangent.complement
#print axioms QGCT.Frames.Tangent.complement
#check QGCT.Frames.square_bound
#print axioms QGCT.Frames.square_bound
#check QGCT.Frames.uniform_row
#print axioms QGCT.Frames.uniform_row
#check QGCT.Frames.regularity
#print axioms QGCT.Frames.regularity
#check QGCT.Frames.Regular.residual
#print axioms QGCT.Frames.Regular.residual
#check QGCT.Frames.minor_zero
#print axioms QGCT.Frames.minor_zero
#check QGCT.Frames.minor_energy
#print axioms QGCT.Frames.minor_energy
#check QGCT.Frames.root_irrational
#print axioms QGCT.Frames.root_irrational
#check QGCT.Frames.forbid
#print axioms QGCT.Frames.forbid
#check QGCT.Frames.no_line
#print axioms QGCT.Frames.no_line
#check QGCT.Frames.excluded
#print axioms QGCT.Frames.excluded
#check QGCT.Frames.strict
#print axioms QGCT.Frames.strict
#check QGCT.Frames.attained
#print axioms QGCT.Frames.attained
#check QGCT.Frames.positive_gap
#print axioms QGCT.Frames.positive_gap
#check QGCT.Frames.criterion
#print axioms QGCT.Frames.criterion
#check QGCT.Frames.flat_iff
#print axioms QGCT.Frames.flat_iff

-- Classical tests on the faces of a counterexample
#check QGCT.Consistency.Faces.FirstError.surrounded
#print axioms QGCT.Consistency.Faces.FirstError.surrounded
#check QGCT.Consistency.Faces.Surrounded.wrong
#print axioms QGCT.Consistency.Faces.Surrounded.wrong
#check QGCT.Consistency.Faces.calibrated_iff
#print axioms QGCT.Consistency.Faces.calibrated_iff
#check QGCT.Consistency.Faces.bracket_iff
#print axioms QGCT.Consistency.Faces.bracket_iff

-- Coexistence at the first failure
#check QGCT.Consistency.Benchmark.Bracket.calibrated
#print axioms QGCT.Consistency.Benchmark.Bracket.calibrated
#check QGCT.Consistency.Benchmark.Bracket.marked
#print axioms QGCT.Consistency.Benchmark.Bracket.marked
#check QGCT.Consistency.Benchmark.Bracket.zero_queries
#print axioms QGCT.Consistency.Benchmark.Bracket.zero_queries
#check QGCT.Consistency.Benchmark.Bracket.adaptive
#print axioms QGCT.Consistency.Benchmark.Bracket.adaptive
#check QGCT.Consistency.Benchmark.cofinal
#print axioms QGCT.Consistency.Benchmark.cofinal

-- Sharp price of a cut along a line
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.eventually_threshold
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.eventually_threshold
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.eventually_discount
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.eventually_discount
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.eventually_assisted
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.eventually_assisted
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.density_lower
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.density_lower
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.density_upper
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.density_upper
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.price_limit
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.price_limit

-- Matching costs on a parity promise
#check QGCT.Quantum.SatBlock.profile
#print axioms QGCT.Quantum.SatBlock.profile
#check QGCT.Quantum.SatBlock.sat_profile
#print axioms QGCT.Quantum.SatBlock.sat_profile

-- Complex Walsh
#check QGCT.WalshComplex.coordinates
#print axioms QGCT.WalshComplex.coordinates
#check QGCT.WalshComplex.real_pair
#print axioms QGCT.WalshComplex.real_pair
#check QGCT.WalshComplex.rank_dual
#print axioms QGCT.WalshComplex.rank_dual
#check QGCT.WalshComplex.norm_dual
#print axioms QGCT.WalshComplex.norm_dual
#check QGCT.WalshComplex.dist_formula
#print axioms QGCT.WalshComplex.dist_formula
#check QGCT.WalshComplex.support
#print axioms QGCT.WalshComplex.support
#check QGCT.WalshComplex.bound
#print axioms QGCT.WalshComplex.bound
#check QGCT.WalshComplex.omega_unit
#print axioms QGCT.WalshComplex.omega_unit
#check QGCT.WalshComplex.one_bit
#print axioms QGCT.WalshComplex.one_bit
#check QGCT.WalshComplex.transform
#print axioms QGCT.WalshComplex.transform
#check QGCT.WalshComplex.l_norm
#print axioms QGCT.WalshComplex.l_norm
#check QGCT.WalshComplex.v_norm
#print axioms QGCT.WalshComplex.v_norm
#check QGCT.WalshComplex.relation
#print axioms QGCT.WalshComplex.relation
#check QGCT.WalshComplex.orthogonal
#print axioms QGCT.WalshComplex.orthogonal
#check QGCT.WalshComplex.rank
#print axioms QGCT.WalshComplex.rank
#check QGCT.WalshComplex.price
#print axioms QGCT.WalshComplex.price
#check QGCT.WalshComplex.action
#print axioms QGCT.WalshComplex.action
#check QGCT.WalshComplex.test_row
#print axioms QGCT.WalshComplex.test_row
#check QGCT.WalshComplex.test_target
#print axioms QGCT.WalshComplex.test_target
#check QGCT.WalshComplex.loss_exact
#print axioms QGCT.WalshComplex.loss_exact
#check QGCT.WalshComplex.realizes
#print axioms QGCT.WalshComplex.realizes
#check QGCT.WalshComplex.minimum
#print axioms QGCT.WalshComplex.minimum
#check QGCT.WalshComplex.strict_advantage
#print axioms QGCT.WalshComplex.strict_advantage

-- Failures at a fixed clause count
#check QGCT.Consistency.Duplicate.field_decodes
#print axioms QGCT.Consistency.Duplicate.field_decodes
#check QGCT.Consistency.Duplicate.inj
#print axioms QGCT.Consistency.Duplicate.inj
#check QGCT.Consistency.Duplicate.copies
#print axioms QGCT.Consistency.Duplicate.copies
#check QGCT.Consistency.Duplicate.Earliest.fails
#print axioms QGCT.Consistency.Duplicate.Earliest.fails
#check QGCT.Consistency.Duplicate.Earliest.dichotomy
#print axioms QGCT.Consistency.Duplicate.Earliest.dichotomy
#check QGCT.Consistency.Duplicate.indexed
#print axioms QGCT.Consistency.Duplicate.indexed
#check QGCT.Consistency.Duplicate.count
#print axioms QGCT.Consistency.Duplicate.count
#check QGCT.Consistency.Duplicate.Earliest.burst
#print axioms QGCT.Consistency.Duplicate.Earliest.burst
#check QGCT.Consistency.Duplicate.burst_iff
#print axioms QGCT.Consistency.Duplicate.burst_iff
#check QGCT.Consistency.Duplicate.dichotomy
#print axioms QGCT.Consistency.Duplicate.dichotomy
#check QGCT.Consistency.Duplicate.cofinal
#print axioms QGCT.Consistency.Duplicate.cofinal
#check QGCT.Consistency.Duplicate.uniform_iff
#print axioms QGCT.Consistency.Duplicate.uniform_iff
#check QGCT.Consistency.Duplicate.Burst.windows
#print axioms QGCT.Consistency.Duplicate.Burst.windows
#check QGCT.Consistency.Duplicate.eventual_iff
#print axioms QGCT.Consistency.Duplicate.eventual_iff

-- Trivalent restriction on SAT units
#check QGCT.Quantum.SatRoute.pin_apart
#print axioms QGCT.Quantum.SatRoute.pin_apart
#check QGCT.Quantum.SatRoute.signed
#print axioms QGCT.Quantum.SatRoute.signed
#check QGCT.Quantum.SatRoute.restrict_tagged
#print axioms QGCT.Quantum.SatRoute.restrict_tagged
#check QGCT.Quantum.SatRoute.compiled
#print axioms QGCT.Quantum.SatRoute.compiled
#check QGCT.Quantum.SatRoute.transfer
#print axioms QGCT.Quantum.SatRoute.transfer
#check QGCT.Quantum.SatRoute.beyond_linear
#print axioms QGCT.Quantum.SatRoute.beyond_linear
#check QGCT.Quantum.SatRoute.sat_full
#print axioms QGCT.Quantum.SatRoute.sat_full
#check QGCT.Quantum.SatRoute.sat_complexity
#print axioms QGCT.Quantum.SatRoute.sat_complexity
#check QGCT.Quantum.SatRoute.network_transfer
#print axioms QGCT.Quantum.SatRoute.network_transfer

-- Many wrong answers at a fixed length
#check QGCT.Quantum.SatRobust.label_sat
#print axioms QGCT.Quantum.SatRobust.label_sat
#check QGCT.Quantum.SatRobust.Block.incomparable
#print axioms QGCT.Quantum.SatRobust.Block.incomparable
#check QGCT.Quantum.SatRobust.network_restriction
#print axioms QGCT.Quantum.SatRobust.network_restriction
#check QGCT.Quantum.SatRobust.many_blocks
#print axioms QGCT.Quantum.SatRobust.many_blocks
#check QGCT.Quantum.SatRobust.robust
#print axioms QGCT.Quantum.SatRobust.robust
#check QGCT.Quantum.SatRobust.sat_errors
#print axioms QGCT.Quantum.SatRobust.sat_errors

-- Encoded variable sets and two scales of growth
#check QGCT.Quantum.SatEntropy.decoder_bound
#print axioms QGCT.Quantum.SatEntropy.decoder_bound
#check QGCT.Quantum.SatEntropy.sets_bound
#print axioms QGCT.Quantum.SatEntropy.sets_bound
#check QGCT.Quantum.SatEntropy.maximum_rate
#print axioms QGCT.Quantum.SatEntropy.maximum_rate
#check QGCT.Quantum.SatEntropy.count_rate
#print axioms QGCT.Quantum.SatEntropy.count_rate
#check QGCT.Quantum.SatEntropy.correction
#print axioms QGCT.Quantum.SatEntropy.correction
#check QGCT.Quantum.SatEntropy.count_correction
#print axioms QGCT.Quantum.SatEntropy.count_correction
#check QGCT.Quantum.SatEntropy.maximum_correction
#print axioms QGCT.Quantum.SatEntropy.maximum_correction
#check QGCT.Quantum.SatEntropy.error_rates
#print axioms QGCT.Quantum.SatEntropy.error_rates
#check QGCT.Quantum.SatEntropy.linear_errors
#print axioms QGCT.Quantum.SatEntropy.linear_errors
#check QGCT.Quantum.SatEntropy.missing_sign
#print axioms QGCT.Quantum.SatEntropy.missing_sign
#check QGCT.Quantum.SatEntropy.error_budget
#print axioms QGCT.Quantum.SatEntropy.error_budget
#check QGCT.Quantum.SatEntropy.error_correction
#print axioms QGCT.Quantum.SatEntropy.error_correction
#check QGCT.Quantum.SatEntropy.error_order
#print axioms QGCT.Quantum.SatEntropy.error_order
#check QGCT.Quantum.SatEntropy.small_errors
#print axioms QGCT.Quantum.SatEntropy.small_errors

-- Energy of shared readers
#check QGCT.Quantum.Reuse.Solves.escape
#print axioms QGCT.Quantum.Reuse.Solves.escape
#check QGCT.Quantum.Reuse.escapes
#print axioms QGCT.Quantum.Reuse.escapes
#check QGCT.Quantum.Reuse.sharp
#print axioms QGCT.Quantum.Reuse.sharp
#check QGCT.Quantum.Reuse.energy_iff
#print axioms QGCT.Quantum.Reuse.energy_iff
#check QGCT.Quantum.Reuse.sat_energy
#print axioms QGCT.Quantum.Reuse.sat_energy
#check QGCT.Quantum.Reuse.tally_pair
#print axioms QGCT.Quantum.Reuse.tally_pair

-- Punctures and anchors
#check QGCT.Consistency.Puncture.OneHole.exact
#print axioms QGCT.Consistency.Puncture.OneHole.exact
#check QGCT.Consistency.Puncture.exact_raw
#print axioms QGCT.Consistency.Puncture.exact_raw
#check QGCT.Consistency.Puncture.exact_canonical
#print axioms QGCT.Consistency.Puncture.exact_canonical
#check QGCT.Consistency.Puncture.sharp
#print axioms QGCT.Consistency.Puncture.sharp

-- Separate names for the failed formulas
#check QGCT.Consistency.Anchor.canonical_iff
#print axioms QGCT.Consistency.Anchor.canonical_iff
#check QGCT.Consistency.Anchor.raw_iff
#print axioms QGCT.Consistency.Anchor.raw_iff
#check QGCT.Consistency.Anchor.normalized_iff
#print axioms QGCT.Consistency.Anchor.normalized_iff

-- Synchronized failures
#check QGCT.Consistency.Bands.descend_owned
#print axioms QGCT.Consistency.Bands.descend_owned
#check QGCT.Consistency.Bands.Source.synchronize
#print axioms QGCT.Consistency.Bands.Source.synchronize
#check QGCT.Consistency.Bands.packed
#print axioms QGCT.Consistency.Bands.packed
#check QGCT.Consistency.Bands.indexed_iff
#print axioms QGCT.Consistency.Bands.indexed_iff
#check QGCT.Consistency.Bands.Group.height
#print axioms QGCT.Consistency.Bands.Group.height
#check QGCT.Consistency.Bands.Group.robust_names
#print axioms QGCT.Consistency.Bands.Group.robust_names
#check QGCT.Consistency.Bands.Group.robust_formulas
#print axioms QGCT.Consistency.Bands.Group.robust_formulas

-- Boundary corrections
#check QGCT.Consistency.Reflection.Initial.correction
#print axioms QGCT.Consistency.Reflection.Initial.correction
#check QGCT.Consistency.Reflection.tail_rank_iff
#print axioms QGCT.Consistency.Reflection.tail_rank_iff
#check QGCT.Consistency.Reflection.tail_psd_iff
#print axioms QGCT.Consistency.Reflection.tail_psd_iff
#check QGCT.Consistency.Reflection.tail_correction_iff
#print axioms QGCT.Consistency.Reflection.tail_correction_iff
#check QGCT.Consistency.Reflection.indexed_iff
#print axioms QGCT.Consistency.Reflection.indexed_iff
#check QGCT.Consistency.Reflection.joined_iff
#print axioms QGCT.Consistency.Reflection.joined_iff
#check QGCT.Consistency.Reflection.Complete.correction
#print axioms QGCT.Consistency.Reflection.Complete.correction
#check QGCT.Consistency.Reflection.deficit
#print axioms QGCT.Consistency.Reflection.deficit
#check QGCT.Consistency.Reflection.correction_deficit
#print axioms QGCT.Consistency.Reflection.correction_deficit
#check QGCT.Consistency.Reflection.slice_deficit
#print axioms QGCT.Consistency.Reflection.slice_deficit

-- Recovery and densities
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Detection.recovery_iff
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Detection.recovery_iff
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Detection.characterization
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Detection.characterization
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Detection.protected_iff
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Detection.protected_iff
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Detection.witness_iff
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Detection.witness_iff
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Detection.core_length
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Detection.core_length
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Detection.all_lengths
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Detection.all_lengths
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Detection.sparse_recovery
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Detection.sparse_recovery

-- Simultaneous tests on plateaux
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Ladder.program_iff
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Ladder.program_iff
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Ladder.combined_rank
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Ladder.combined_rank
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Ladder.unbounded_gain
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Ladder.unbounded_gain
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Ladder.reverse_iff
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Ladder.reverse_iff
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Ladder.finite_only
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Ladder.finite_only
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Ladder.simultaneous
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Ladder.simultaneous
#check QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Ladder.all_bands
#print axioms QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay.Ladder.all_bands

-- Real versus complex price beyond the threshold
#check QGCT.WalshGap.deviation_strict
#print axioms QGCT.WalshGap.deviation_strict
#check QGCT.WalshGap.deviation_variance
#print axioms QGCT.WalshGap.deviation_variance
#check QGCT.WalshGap.residual_identity
#print axioms QGCT.WalshGap.residual_identity
#check QGCT.WalshGap.loss_gap
#print axioms QGCT.WalshGap.loss_gap
#check QGCT.WalshGap.quantitative
#print axioms QGCT.WalshGap.quantitative
#check QGCT.WalshGap.strict
#print axioms QGCT.WalshGap.strict
#check QGCT.WalshGap.advantage
#print axioms QGCT.WalshGap.advantage

-- Error width as a proportion of all unit supports
#check QGCT.Quantum.SatEntropy.repair_count
#print axioms QGCT.Quantum.SatEntropy.repair_count
#check QGCT.Quantum.SatEntropy.split_budget_sharp
#print axioms QGCT.Quantum.SatEntropy.split_budget_sharp
#check QGCT.Quantum.SatEntropy.split_budget_iff
#print axioms QGCT.Quantum.SatEntropy.split_budget_iff
#check QGCT.Quantum.SatEntropy.sunny_pad
#print axioms QGCT.Quantum.SatEntropy.sunny_pad
#check QGCT.Quantum.SatEntropy.valid_weight
#print axioms QGCT.Quantum.SatEntropy.valid_weight
#check QGCT.Quantum.SatEntropy.support_layer
#print axioms QGCT.Quantum.SatEntropy.support_layer
#check QGCT.Quantum.SatEntropy.budgetSets_quarter
#print axioms QGCT.Quantum.SatEntropy.budgetSets_quarter
#check QGCT.Quantum.SatEntropy.budget_cut
#print axioms QGCT.Quantum.SatEntropy.budget_cut
#check QGCT.Quantum.SatEntropy.fill_blocks
#print axioms QGCT.Quantum.SatEntropy.fill_blocks
#check QGCT.Quantum.SatEntropy.interior_cut
#print axioms QGCT.Quantum.SatEntropy.interior_cut
#check QGCT.Quantum.SatEntropy.trim
#print axioms QGCT.Quantum.SatEntropy.trim
#check QGCT.Quantum.SatEntropy.unread_density
#print axioms QGCT.Quantum.SatEntropy.unread_density
#check QGCT.Quantum.SatEntropy.unit_density
#print axioms QGCT.Quantum.SatEntropy.unit_density

-- Sharp variable support counts
#check QGCT.NameGrowth.raw_support
#print axioms QGCT.NameGrowth.raw_support
#check QGCT.NameGrowth.raw_count
#print axioms QGCT.NameGrowth.raw_count
#check QGCT.NameGrowth.raw_lower_of_two
#print axioms QGCT.NameGrowth.raw_lower_of_two
#check QGCT.NameGrowth.raw_upper
#print axioms QGCT.NameGrowth.raw_upper
#check QGCT.NameGrowth.moment_bound
#print axioms QGCT.NameGrowth.moment_bound
#check QGCT.NameGrowth.upper
#print axioms QGCT.NameGrowth.upper
#check QGCT.NameGrowth.log_product
#print axioms QGCT.NameGrowth.log_product
#check QGCT.NameGrowth.lower
#print axioms QGCT.NameGrowth.lower
#check QGCT.NameGrowth.Ordered.choices_card
#print axioms QGCT.NameGrowth.Ordered.choices_card
#check QGCT.NameGrowth.rows_guard
#print axioms QGCT.NameGrowth.rows_guard
#check QGCT.NameGrowth.chosen
#print axioms QGCT.NameGrowth.chosen
#check QGCT.NameGrowth.matching
#print axioms QGCT.NameGrowth.matching
#check QGCT.NameGrowth.Sharp.sandwich
#print axioms QGCT.NameGrowth.Sharp.sandwich
#check QGCT.NameGrowth.Sharp.shift
#print axioms QGCT.NameGrowth.Sharp.shift
#check QGCT.NameGrowth.Sharp.polynomial
#print axioms QGCT.NameGrowth.Sharp.polynomial
#check QGCT.NameGrowth.number_sharp
#print axioms QGCT.NameGrowth.number_sharp
#check QGCT.NameGrowth.unit_bracket
#print axioms QGCT.NameGrowth.unit_bracket
#check QGCT.NameGrowth.yes_bracket
#print axioms QGCT.NameGrowth.yes_bracket
#check QGCT.NameGrowth.error_bracket
#print axioms QGCT.NameGrowth.error_bracket
#check QGCT.NameGrowth.raw_sharp
#print axioms QGCT.NameGrowth.raw_sharp
#check QGCT.NameGrowth.unit_sharp
#print axioms QGCT.NameGrowth.unit_sharp
#check QGCT.NameGrowth.positive_sharp
#print axioms QGCT.NameGrowth.positive_sharp
#check QGCT.NameGrowth.errors_sharp
#print axioms QGCT.NameGrowth.errors_sharp
#check QGCT.NameGrowth.strict_correction
#print axioms QGCT.NameGrowth.strict_correction
#check QGCT.NameGrowth.support_gap
#print axioms QGCT.NameGrowth.support_gap

-- Concentration of name lengths
#check QGCT.NameGrowth.tilted
#print axioms QGCT.NameGrowth.tilted
#check QGCT.NameGrowth.cut_limit
#print axioms QGCT.NameGrowth.cut_limit
#check QGCT.NameGrowth.profile_cut_limit
#print axioms QGCT.NameGrowth.profile_cut_limit
#check QGCT.NameGrowth.tilt_choice
#print axioms QGCT.NameGrowth.tilt_choice
#check QGCT.NameGrowth.absorb
#print axioms QGCT.NameGrowth.absorb
#check QGCT.NameGrowth.two_tails
#print axioms QGCT.NameGrowth.two_tails
#check QGCT.NameGrowth.bound_far
#print axioms QGCT.NameGrowth.bound_far
#check QGCT.NameGrowth.Sharp.eventually_pos
#print axioms QGCT.NameGrowth.Sharp.eventually_pos
#check QGCT.NameGrowth.Sharp.shift_sub
#print axioms QGCT.NameGrowth.Sharp.shift_sub
#check QGCT.NameGrowth.family_populated
#print axioms QGCT.NameGrowth.family_populated
#check QGCT.NameGrowth.unit_populated
#print axioms QGCT.NameGrowth.unit_populated
#check QGCT.NameGrowth.raw_populated
#print axioms QGCT.NameGrowth.raw_populated
#check QGCT.NameGrowth.errors_populated
#print axioms QGCT.NameGrowth.errors_populated
#check QGCT.NameGrowth.antichain_populated
#print axioms QGCT.NameGrowth.antichain_populated
#check QGCT.NameGrowth.Populated.typical
#print axioms QGCT.NameGrowth.Populated.typical
#check QGCT.NameGrowth.raw_typical
#print axioms QGCT.NameGrowth.raw_typical
#check QGCT.NameGrowth.unit_typical
#print axioms QGCT.NameGrowth.unit_typical
#check QGCT.NameGrowth.errors_typical
#print axioms QGCT.NameGrowth.errors_typical
#check QGCT.NameGrowth.antichain_typical
#print axioms QGCT.NameGrowth.antichain_typical
#check QGCT.NameGrowth.Populated.near_half
#print axioms QGCT.NameGrowth.Populated.near_half
#check QGCT.NameGrowth.Populated.near_populated
#print axioms QGCT.NameGrowth.Populated.near_populated
#check QGCT.NameGrowth.Populated.finite
#print axioms QGCT.NameGrowth.Populated.finite
#check QGCT.NameGrowth.bulk_errors
#print axioms QGCT.NameGrowth.bulk_errors

-- A quantum register and a classical label
#check QGCT.NameGrowth.observable_energy
#print axioms QGCT.NameGrowth.observable_energy
#check QGCT.NameGrowth.observable_bound
#print axioms QGCT.NameGrowth.observable_bound
#check QGCT.NameGrowth.colored_bound
#print axioms QGCT.NameGrowth.colored_bound
#check QGCT.NameGrowth.vec_inner
#print axioms QGCT.NameGrowth.vec_inner
#check QGCT.NameGrowth.purity_le
#print axioms QGCT.NameGrowth.purity_le
#check QGCT.NameGrowth.state_norm
#print axioms QGCT.NameGrowth.state_norm
#check QGCT.NameGrowth.observable_norm
#print axioms QGCT.NameGrowth.observable_norm
#check QGCT.NameGrowth.effect_observable
#print axioms QGCT.NameGrowth.effect_observable
#check QGCT.NameGrowth.effect_inner
#print axioms QGCT.NameGrowth.effect_inner
#check QGCT.NameGrowth.effect_norm
#print axioms QGCT.NameGrowth.effect_norm
#check QGCT.NameGrowth.basis_reads
#print axioms QGCT.NameGrowth.basis_reads
#check QGCT.NameGrowth.parity_formula
#print axioms QGCT.NameGrowth.parity_formula
#check QGCT.NameGrowth.parity_orthogonal
#print axioms QGCT.NameGrowth.parity_orthogonal
#check QGCT.NameGrowth.parity_balance
#print axioms QGCT.NameGrowth.parity_balance
#check QGCT.NameGrowth.parity_short
#print axioms QGCT.NameGrowth.parity_short
#check QGCT.NameGrowth.memory_bound
#print axioms QGCT.NameGrowth.memory_bound
#check QGCT.NameGrowth.cost_lower
#print axioms QGCT.NameGrowth.cost_lower
#check QGCT.NameGrowth.basis_cost
#print axioms QGCT.NameGrowth.basis_cost
#check QGCT.NameGrowth.price_spec
#print axioms QGCT.NameGrowth.price_spec
#check QGCT.NameGrowth.price_bounds
#print axioms QGCT.NameGrowth.price_bounds
#check QGCT.NameGrowth.price_one
#print axioms QGCT.NameGrowth.price_one
#check QGCT.NameGrowth.price_sharp
#print axioms QGCT.NameGrowth.price_sharp
#check QGCT.NameGrowth.error_price
#print axioms QGCT.NameGrowth.error_price
