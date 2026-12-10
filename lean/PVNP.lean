import PVNP.PartI
import PVNP.PartII
import PVNP.PartIII
import PVNP.PartIExtended
import PVNP.PartIIExtended
import PVNP.PartIIIExtended
import PVNP.CurvatureBarrier
import PVNP.Communication
import PVNP.Tseitin
import PVNP.PhysicalBounds
import PVNP.CurvatureCommunication
import PVNP.HamiltonianTransport
import PVNP.PhaseObservability
import PVNP.FixedMassNodal
import PVNP.ExpandingDomain
import PVNP.SplitSATCapacity
import PVNP.CrossingCapacity
import PVNP.CrossingTrace
import PVNP.CrossingSplice
import PVNP.CrossingDiagonal
import PVNP.CrossingHennie
import PVNP.CrossingSAT
import PVNP.CrossingSATSets
import PVNP.TMCellCompiler
import PVNP.ReplayCost
import PVNP.LocalityLowerBound
import PVNP.RadiusCausality
import PVNP.MultiStageCausality
import PVNP.TMGlobal
import PVNP.TMStayTrace
import PVNP.MachineCode
import PVNP.MachineDecoder
import PVNP.MachineTableDecoder
import PVNP.MachineDecoderSound
import PVNP.FiniteWCCCode
import PVNP.OracleObstruction
import PVNP.TMHeadMotion
import PVNP.TMHeadSupport
import PVNP.TMHeadUniqueRight
import PVNP.TMHeadUniqueLeft
import PVNP.TMHeadStep
import PVNP.TMMovingTrace
import PVNP.DiscreteMachines
import PVNP.TMtoWCC
import PVNP.WCCtoTM
import PVNP.ComplexityEquivalence
import PVNP.MachineSerialization
import PVNP.BandlimitedNoisyPacking
import PVNP.FourierReceiverProjection
import PVNP.DecisionVsEncodingCounterexample
import PVNP.PartIIIAnalytic
import PVNP.DiscreteCurvatureRail
import PVNP.PhysicalComplexityClasses
import PVNP.WitnessSizeUniformity
import PVNP.FourierTorusReceiver
import PVNP.PSubsetNP
import PVNP.CircleSpectralGap
import PVNP.WCTPlaneWave
import PVNP.TMScan
import PVNP.TMStackScan
import PVNP.SATVerifier
import PVNP.PartIIIHighFreq3D
import PVNP.TransportCalculus
import PVNP.ContinuumFlux
import PVNP.ContinuumFluxBudget
import PVNP.AnalogSplitSATCapacity
import PVNP.R03_CurvatureComplexity
import PVNP.R12_DiscreteEquivalence
import PVNP.R13_PhysicalComplexity
import PVNP.PhysicalModelAudit
import PVNP.WCCRadius
import PVNP.WCCGenerality
import PVNP.WCCDFiniteSupport
import PVNP.WCCDFiniteSnapshot
import PVNP.WCCDFiniteWork
import PVNP.SweepTM
import PVNP.WCCDCyclic
import PVNP.WCCDSweep
import PVNP.WCCDSweepSteps
import PVNP.WCCDSweepLoops
import PVNP.WCCDSweepRound
import PVNP.WCCDSweepBuild
import PVNP.WCCDSweepMain
import PVNP.PartIPsiSat
import PVNP.PartISeparation
import PVNP.WCTDependencyClosure
import PVNP.PartILocality
import PVNP.PartIDimLock
import PVNP.PartIIManuscript
import PVNP.ManuscriptRemarks
import PVNP.PartIITuringModel
import PVNP.PartIITwoPhase
import PVNP.PartIIUniform
import PVNP.UniformSimLib
import PVNP.UniformSimProg
import PVNP.UniformSimSem
import PVNP.UniformSimMath
import PVNP.UniformSimPre
import PVNP.UniformSimGrow
import PVNP.UniformSimLoad
import PVNP.UniformSimInit
import PVNP.UniformSimPack
import PVNP.UniformSimRot
import PVNP.UniformSimApply
import PVNP.UniformSimRound
import PVNP.UniformSimMain
import PVNP.PartIIUniformEquiv
import PVNP.WCTLattice
import PVNP.WCTLatticeGlobalBounds
import PVNP.WCTMeshScaling

import PVNP.DecoderUniformity

import PVNP.WCTLatticeGlobal

-- Phase VI: periodic torus well-posedness and F-1 continuum flux.
import PVNP.TorusWellPosed
import PVNP.TorusFlux
import PVNP.PhysicalReadoutCapacity

-- Phase IX: exact target statement and no-go theorems for candidate invariants.
import PVNP.SATTarget
import PVNP.TseitinSAT
import PVNP.VerifierCrossing

-- Phase X: first-answer Turing machine simulation by bounded-fan-in circuits.
import PVNP.TMBooleanTableau
import PVNP.SATProjection
import PVNP.CrossingSATMatrix

-- CL-1, part 1: the Cook–Levin tableau formula (mathematical reduction to dense SAT).
import PVNP.CookLevinTableau

-- CL-1, parts 2–3: the uniform Cook–Levin generator (a sweep program compiled to a single-tape
-- TM), its composition with a SAT_dense decider, and SATLowerBound ↔ P_TM ≠ NP_TM.
import PVNP.CookLevinKit
import PVNP.CookLevinHorner
import PVNP.CookLevinBits
import PVNP.CookLevinMain
import PVNP.CookLevinLabels
import PVNP.CookLevinGen
import PVNP.CookLevinDecide
import PVNP.CookLevinUniform

-- Part II, thm:conditional_np_safety (II-24): closure of P_TM under finite modification and the
-- conditional NP-safety theorem under the manuscript's premises (i)–(iii).
import PVNP.FiniteModification
import PVNP.ConditionalNPSafety

-- I-11: explicit diagonal obstruction to unrestricted physical encoders.
import PVNP.PhysicalDiagonal

-- Preserve prior Phase XI quadratic lower-bound and finite toroidal formalizations.
import PVNP.PhaseXIQuadratic
import PVNP.ToroidalDiagonal

-- I-3: formula-independent phase locking is not a SAT criterion.
import PVNP.PhaseLockScope

-- Phase X ranked-DAG construction: explicit register and tableau size bounds.
import PVNP.CircuitCookLevin

-- Original two-phase decoder, phase-energy readout and separator bounds.
import PVNP.TwoPhaseDecoder
import PVNP.TwoPhaseUniform
import PVNP.TwoPhaseRadius
import PVNP.PhasePenaltyMargin
import PVNP.SeparatorPrice
-- First-answer complexity with the two length/decider quantifier orders.
import PVNP.FiniteHorizonSAT
import PVNP.QuadraticHorizon

-- Phase XIII: uniform unsatisfiable logical-energy gap and certified readout.
import PVNP.PhasePenaltyGap

-- Phase XIII: exact one-dimensional canonical W_M lattice bitmap.
import PVNP.TwoPhaseWindowShape

-- Phase XIV: full canonical one-dimensional W_M window output word.
import PVNP.TwoPhaseWindowWord

-- Phase XIV: an actual finite-state zero-radius MTM lattice FP witness.
import PVNP.TwoPhaseConstantWindow

-- Phase XIV: literal-output finite-control MTM and constant-radius W_M FP candidate.
import PVNP.TwoPhaseFixedWord

-- Phase XV: machine definitions and fixed-prefix writer.
import PVNP.TwoPhasePolynomialWriter
import PVNP.TwoPhasePrefixWriter
-- Phase XVIII: concrete step semantics, assembler/Horner execution, both
-- first-halt output words and unconditional FP witnesses for original W_M.
-- This import is the full-build gate for original II-10.
import PVNP.TwoPhasePolynomialFP
-- Phase XVI: a formula-dependent finite toroidal CNF consistency equivalence.
-- Logical constraint system only; does not establish physical I-37.
import PVNP.ToroidalCNFLock
-- Phase XVI: abstract amplitude-scaling obstruction (I-31 necessary assumption).
import PVNP.SeparatorAmplitude

-- Phase XVII: charged finite-row logical torus and sharp detector-contrast ray price.
import PVNP.ToroidalFiniteRows
import PVNP.SeparatorNormalizedRay

-- Phase XVIII: the modules behind `PVNP.TwoPhasePolynomialFP` (imported above), listed so
-- that each is a named build target. Exec: instruction-level transitions of `build P`;
-- State: abstract work-region state; Program: assembler semantics and Horner's rule;
-- Outputs: first halt and output word.
import PVNP.TwoPhasePolynomialExec
import PVNP.TwoPhasePolynomialState
import PVNP.TwoPhasePolynomialProgram
import PVNP.TwoPhasePolynomialOutputs

-- Phase XVIII, I-31: the uniform separator price fails on the frozen torus at fixed contrast;
-- the corrected price depends on the transition width.
import PVNP.SeparatorFrozen
-- Phase XVIII, I-32: in the charged constant model, expander interface growth for dense SAT
-- is equivalent to P_TM ≠ NP_TM.
import PVNP.ExpanderInterfaceBarrier
-- Phase XVIII, I-37, I-3 and III-22: the frozen flow is time-reversible, so it cannot lock
-- into a stable lock set from outside it, and backward evolution is conjugated forward evolution.
import PVNP.TorusNoLocking
-- Phase XVIII, I-16 and I-2: conj:wcc_depth for dense SAT is P_TM ≠ NP_TM; explicit states are
-- always constructible.
import PVNP.DepthBarrier

-- WCT-specific SAT readout: charged, approximate initial blindness and noisy final margins.
import PVNP.PhysicalSATReadout

-- Interwoven-Ψ SAT: logical, coupling and curvature energies on the phase torus; when the
-- SAT ⟺ zero-ground-energy correspondence survives added terms; I-37 with locking defined.
import PVNP.InterwovenSAT
-- Frozen-torus SAT device: device-form readout bound without Γ > 0, flux constant bounded by
-- prepared mass and energy, preloaded-answer countermodel, necessity of initial blindness.
import PVNP.WCTSATDevice
-- A superpolynomial physical resource bound for SAT over any class containing the charged
-- zero-mode devices proves P_TM ≠ NP_TM; in the zero-mode class it is equivalent to it.
import PVNP.WCTSATScaling
-- A blind (equal initial readings) SAT-correct frozen-torus device whose curvature budget is one
-- constant for every formula: two-mode readings and fluxes computed exactly.
import PVNP.WCTSATBlind
import PVNP.WCTLocalSATEnergy
import PVNP.WCTDistributedSAT
-- Part I I-3 adversarial test: satisfiable 3-CNF with a nonglobal sign-blind energy well.
import PVNP.SATFalseWell
-- Part II: exact finite-set Fourier spectral tail bound from the actual torus Laplacian weights.
import PVNP.TorusSpectralTail
-- Part III: conserved-data time-uniform Laplacian and regularized curvature envelope on frozen PDE.
import PVNP.WCTRegularizedCeiling
-- Phase XXII, I-37: spatial-torus locking realization, conservative locks, no attracting locks.
import PVNP.SpatialToroidalLocking
-- Phase XXII, I-3: false-well trapping for every energy-monotone evolution, corner counterexamples.
import PVNP.SATDynamicsObstruction
-- Phase XXII, I-2: every reading of the symbolic separation conjecture, with I-16/I-32 links.
import PVNP.NonconstructibleFamily
-- Phase XXII, I-11: zero-mode class equality and finite-precision robustness of the readout.
import PVNP.ContinuumPrecision

import PVNP.SATForcedBarrier
import PVNP.TorusGalerkinCertificate
import PVNP.SATForcedEscape

import PVNP.TorusGalerkinTrajectory

import PVNP.FiniteNonlinearResidual

import PVNP.CertifiedIntegrator

import PVNP.WeakNormApproximation

import PVNP.GalerkinConservation

import PVNP.WeakGlobalComparison

import PVNP.UniformGalerkinRadius

import PVNP.RoundedStepBudget

import PVNP.FiniteDetector

import PVNP.RestrictedResourceBudget

import PVNP.SidebandAmplification
-- Phase XXVI: exponential sensitivity is not exponential cost (Taylor terms linear in bits and growth).
import PVNP.ExpTaylorAmplification
-- Phase XXVII: exact finite-bit evaluation of the exponential partial sum (polynomial sizes).
import PVNP.ExpTaylorBits
-- Phase XXVIII: majorant bounds for cubic–quintic Taylor recursions (temporal analyticity radius).
import PVNP.TaylorMajorant
-- Phase XXVIII: the frozen nonlinearity obeys the cubic–quintic Taylor majorant.
import PVNP.GalerkinTaylorNorm
-- Phase XXVIII: the actual Galerkin trajectory is the sum of its Taylor series.
import PVNP.GalerkinTaylorSeries
-- Phase XXVIII: certified multi-step Taylor integrator for the frozen Galerkin flow.
import PVNP.TaylorIntegrator
-- Phase XXVIII: spatial mode counts, analytic versus Sobolev tails.
import PVNP.SpatialModeCount
-- Phase XXIX: cutoff-independent analytic norms and the analytic Banach algebra.
import PVNP.AnalyticNorm
-- Phase XXIX: propagation of analytic regularity, uniform over Galerkin truncations.
import PVNP.AnalyticPropagation
-- Phase XXIX: end-to-end simulation of the frozen flow from analytic data.
import PVNP.AnalyticSimulation
-- Phase XXIX: verified binary addition, subtraction and comparison on the compiled TM.
import PVNP.SweepArith
-- Phase XXX: verified shift-and-add multiplication on the compiled TM.
import PVNP.SweepMul
-- Phase XXX: resonance structure of the frozen dispersion (no small divisors, nontrivial resonances).
import PVNP.FrozenResonance
-- Phase XXXI: verified binary long division and certified fixed-point rounding on the TM.
import PVNP.SweepDiv
-- Phase XXXI: the detector sees the Fourier tail quadratically (static detector-specific bound).
import PVNP.DetectorQuadratic
-- Phase XXXI: dual-weighted residuals (module estimate, dual tail, quadratic residual).
import PVNP.DualResidual
-- Phase XXXI (continued): the dynamic detector theorem along the Galerkin flow.
import PVNP.DetectorDynamic
-- Phase XXXII: the dynamic detector theorem for the continuum PDE.
import PVNP.DetectorPDE
-- Phase XXXII: sequential composition of verified sweep programs (exact charged costs).
import PVNP.SweepCompose
-- Phase XXXII: track lenses (verified alphabet translations) for sweep programs.
import PVNP.SweepLens
-- Phase XXXII: certified fixed-point and two's-complement arithmetic by composition.
import PVNP.SweepFixMul
-- Phase XXXII: almost conservation of analytic energies; polynomial analyticity radius.
import PVNP.AnalyticAlmostConservation
-- Phase XXXII: certified complex fixed-point arithmetic by multi-stage composition.
import PVNP.SweepComplex
-- Phase XXXII: loops of verified sweep programs (data-dependent iteration).
import PVNP.SweepLoop
-- Phase XXXII: shifting a track by a binary counter (the first application of the loop).
import PVNP.SweepLayout
-- Phase XXXII: signed fixed-point division with certified rounding (four-stage composite).
import PVNP.SweepSDiv
-- Phase XXXII: the Euclidean algorithm and normalization of fractions (a loop of verified programs).
import PVNP.SweepGcd
-- Phase XXXII: normalized rational arithmetic (sums and products of signed fractions).
import PVNP.SweepRat
-- Phase XXXII: uniform access to packed words (shift right by a counter, then mask).
import PVNP.SweepAccess
-- Phase XXXII: polynomial evaluation by a Horner loop with indexed coefficient access.
import PVNP.SweepPoly
-- Phase XXXII: finite Fourier convolution by Kronecker substitution (real and complex, on mode boxes).
import PVNP.SweepConv
-- Phase XXXII: certified pi on the TM (Euler's arctangent formula, two loops of verified programs).
import PVNP.SweepPi
-- Phase XXXII: a register machine on tracks, compiled to single-tape TMs with exact costs.
import PVNP.SweepReg
-- Phase XXXII: register programs with verified values and costs (shifts, multiplication, division).
import PVNP.SweepRegLib
-- Phase XXXII: Kronecker packing of Taylor series of Fourier arrays (one multiplication per Cauchy product).
import PVNP.EvalKron
-- Phase XXXII: the Galerkin Taylor coefficients as an exact Gaussian-integer recurrence.
import PVNP.EvalTaylor
-- Phase XXXII: word-level register programs (read/write packed words, clean arithmetic).
import PVNP.EvalWords
-- Phase XXXII: bookkeeping for one order of the integer Taylor recurrence.
import PVNP.EvalLevel
-- Phase XXXII: the products of one order of the integer Taylor recurrence as a register program.
import PVNP.EvalRec
-- Phase XXXII: register programs on integer files (composable specifications, counted loops).
import PVNP.EvalSpec
-- Phase XXXII: the mode loop of one order of the integer Taylor recurrence, with exact values.
import PVNP.EvalMode
-- Phase XXXII: the integer Taylor recurrence over all orders as a register program (level loop).
import PVNP.EvalOrder
-- Phase XXXII: one integration step on the TM (packed Horner sum over orders, rounding loop).
import PVNP.EvalStep
-- Phase XXXII: the integration loop on the TM (rounded Taylor steps, exact values and costs).
import PVNP.EvalInteg
-- Phase XXXII: the detector readout on the TM (two Kronecker products, centre word, comparison).
import PVNP.EvalReadout
-- Phase XXXII: the restricted device class, the analytic error budget, the setup, the loader,
-- the end-to-end evaluator and `P_phys,restricted ⊆ P_TM`.
import PVNP.EvalDevice
import PVNP.EvalBudget
import PVNP.EvalBounds
import PVNP.EvalParams
import PVNP.EvalSetup
import PVNP.EvalStages
import PVNP.EvalLoad
import PVNP.EvalBoot
import PVNP.EvalProg
import PVNP.EvalRun
import PVNP.EvalLink
import PVNP.EvalMain
import PVNP.EvalSize
import PVNP.EvalChoose
import PVNP.EvalSeparation
import PVNP.EvalGauge
import PVNP.PhysicalTMEmbedding
import PVNP.ControlledSATRealization
import PVNP.WCCDepthLowerBound
import PVNP.InterfaceComplexity
import PVNP.ActivityTradeoff
import PVNP.DegreeFrontier
import PVNP.LandscapeAccess
import PVNP.RecursiveElimination
import PVNP.ConservationCompatibility
import PVNP.RelativizationBarrier
import PVNP.NaturalProofsBarrier
import PVNP.AlgebrizationBarrier
import PVNP.LowerBoundFramework
import PVNP.InterfaceScope

-- Native MTM sequential composition controller and charged transfer.
import PVNP.MTMCompose

-- I-32 under its published admissibility conditions (Part I, Appendix L).
import PVNP.LockedExpanderScope
-- I-32 in the published stationary-witness semantics (Part I, eqs. (8)-(9), Appendices K-L).
import PVNP.StationaryWitness
-- Native subroutine calls on the manuscript machine `MTM` (isolated scratch, query copying,
-- answer extraction, restoration of the host tape).
import PVNP.MTMSubroutine
-- The self-reduction of dense CNF-SAT used by the native search machine.
import PVNP.SATSelfReduction
-- Native search-to-decision for dense CNF-SAT on `MTM` (#102).
import PVNP.SATSearchNative
-- I-16 as published: Conjecture 9.3 of Part I (Zenodo 17743607, p. 28).
import PVNP.PublishedWCCDepth
-- Native decision from search for dense CNF-SAT on `MTM`: the search reading of I-2 is exactly
-- `P_TM ≠ NP_TM` (#102).
import PVNP.SATDecideNative
-- Machines with finitely many tapes on the manuscript machine `MTM`: single-tape/multitape
-- correspondence for `P` and `FP` (Part I, verifier lemma: "standard multitape implementation").
import PVNP.MultiTape
-- Representation-independent invariant program for the SAT lower bound: soundness of the program,
-- the exact invariant (circuit complexity) and regression tests of candidate invariants (#102).
import PVNP.InvariantRegression
-- Well-posedness of the classical question: Π₂ normal form of `P_TM ≠ NP_TM` with an explicit
-- matrix, and an unconditional lower bound for the time-bounded diagonal (registry C13).
import PVNP.WellPosedness
-- I-2 mechanism: no clause-superposition readout of bounded interaction order decides
-- satisfiability (Tseitin chains, phase orthogonality); exact degree and round bounds.
import PVNP.InterferenceOrder
-- I-2 and I-32 invariants against the natural-proofs criteria: PARITY ∈ P_TM maximises both,
-- the cube separator property is large but not useful, and the cube reading of I-32 holds for
-- SAT_dense without separating.
import PVNP.CubeInterface
-- The exact relationship of I-2, I-16 and I-32 to `P_TM ≠ NP_TM`.
import PVNP.ObligationCore
import PVNP.LocalityBarrier
import PVNP.RepresentationInvariance
import PVNP.GeometricConfinement
import PVNP.ResourceTransfer
import PVNP.ObstructionGraph
