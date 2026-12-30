# Vendored PaperLib modules

The Lean files under `PaperLib/` in this directory are copied **unchanged** (byte-identical,
including their original headers) from PaperLib, the shared library of
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), released under
the Apache License, Version 2.0 (copy in `LICENSE`, taken from the same commit).

Upstream commit: 73c76b4ba5589d4214cc55baeacc7d3984d29c86

Module names are unchanged (`PaperLib.…`), so declarations, auxiliary names and the library pins
of `frozen-manifest.json` are the same as with PaperLib as a Lake dependency. The files are built
as the `PaperLib` library of this package (`lakefile.toml`) with the Lean options of PaperLib's own
lakefile at that commit. Their requirements (Mathlib `v4.36.0` = fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Tau Ceti d91980bdc255e6e50506be147ad9bcb88eb9fcc0) are required directly.

Why vendored: as a Lake dependency, the whole of formal-papers (and with it cslib and
cslib-frontier) became part of this package's dependency closure; only the modules below are used.

## Contents

The 174 modules below contain the import closure, inside PaperLib, of the
31 PaperLib modules imported directly by `ReactionDiffusionLib/` (marked below), plus `LICENSE`.

- `PaperLib.AlgebraicGeometry.Surface.ZariskiDecomposition`
- `PaperLib.Analysis.Calculus.FullSpaceDivergence`
- `PaperLib.Analysis.Convolution.HalfSpaceMollifier`
- `PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.EllipticPDE.BoundaryFlattening`
- `PaperLib.Analysis.EllipticPDE.BoundarySchauder` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.EllipticPDE.ChartBootstrap`
- `PaperLib.Analysis.EllipticPDE.DirichletHolderSpace` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.EllipticPDE.DirichletLaplacian`
- `PaperLib.Analysis.EllipticPDE.DomainGeometry` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.EllipticPDE.DomainInterpolation` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.EllipticPDE.HalfBallTaylor`
- `PaperLib.Analysis.EllipticPDE.HalfSpaceGeometry` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.EllipticPDE.HalfSpacePerturbation`
- `PaperLib.Analysis.EllipticPDE.HalfSpaceReflection`
- `PaperLib.Analysis.EllipticPDE.HalfSpaceResolvent` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.EllipticPDE.HalfSpaceSchauder`
- `PaperLib.Analysis.EllipticPDE.LaplacianBoundaryHolder`
- `PaperLib.Analysis.EllipticPDE.MaximumPrinciple`
- `PaperLib.Analysis.EllipticPDE.NonDivergence` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.EllipticPDE.RegularDomains` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.EllipticPDE.Schauder`
- `PaperLib.Analysis.EllipticPDE.SchauderBoundaryEstimate`
- `PaperLib.Analysis.EllipticPDE.SchauderBoundaryPullback` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.EllipticPDE.SchauderDirichletExistence`
- `PaperLib.Analysis.EllipticPDE.TubularProjection` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.EllipticPDE.WholeSpaceResolvent`
- `PaperLib.Analysis.FixedPoint.KrasnoselskiiCone`
- `PaperLib.Analysis.FixedPoint.SchaeferRetraction`
- `PaperLib.Analysis.Fredholm.CalkinAlgebra`
- `PaperLib.Analysis.FreeBoundary.SmoothDomain` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.Harmonic.KelvinTransform`
- `PaperLib.Analysis.Holder.BoundaryC1Holder`
- `PaperLib.Analysis.Holder.BoundaryRescaling`
- `PaperLib.Analysis.Holder.BoundaryTrace`
- `PaperLib.Analysis.Holder.CkDomainNormal`
- `PaperLib.Analysis.Holder.ClosureC1Holder`
- `PaperLib.Analysis.Holder.DomainOperations`
- `PaperLib.Analysis.Holder.Equiv`
- `PaperLib.Analysis.Holder.HarmonicC1Holder`
- `PaperLib.Analysis.Holder.TwoBoundaryGluing`
- `PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart`
- `PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen`
- `PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicABP` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicCovering` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Pucci`
- `PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Viscosity`
- `PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicInkSpots` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.Normed.BanachLattice.ConeSpan`
- `PaperLib.Analysis.Normed.BanachLattice.OrderedCone`
- `PaperLib.Analysis.Normed.ComplexificationSpectrum`
- `PaperLib.Analysis.Normed.KreinRutman.Basic`
- `PaperLib.Analysis.Normed.KreinRutman.ResolventPositivity`
- `PaperLib.Analysis.Normed.KreinRutman.Theorem`
- `PaperLib.Analysis.PDE.HalfSpaceLaplacian`
- `PaperLib.Analysis.PDE.HalfSpaceLift`
- `PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs`
- `PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry`
- `PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartSurfaceIntegration`
- `PaperLib.Analysis.PDE.SchauderLayerFoundation.CkHolderGreen`
- `PaperLib.Analysis.PDE.SchauderLayerFoundation.EpigraphDivergence`
- `PaperLib.Analysis.PDE.SchauderLayerFoundation.ParabolicDomainBridge` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.PDE.SemilinearNeumannProof.DefiningCharts` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryCutoff`
- `PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryExtension`
- `PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryLift`
- `PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryNormal` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryStraightening` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.ParabolicEllipticSchauder.ChartAssembly`
- `PaperLib.Analysis.ParabolicEllipticSchauder.ConormalChart`
- `PaperLib.Analysis.ParabolicEllipticSchauder.CutoffExtension`
- `PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.ParabolicEllipticSchauder.DetiltIsometry` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.ParabolicEllipticSchauder.EllipticIsomorphism.Basic`
- `PaperLib.Analysis.ParabolicEllipticSchauder.EllipticIsomorphism.DampedHeat`
- `PaperLib.Analysis.ParabolicEllipticSchauder.EvenHeatPotential`
- `PaperLib.Analysis.ParabolicEllipticSchauder.EvenReflection`
- `PaperLib.Analysis.ParabolicEllipticSchauder.GlobalDiffeoInverse`
- `PaperLib.Analysis.ParabolicEllipticSchauder.HolderCalc` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.ParabolicEllipticSchauder.HolderCalculus`
- `PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.ParabolicEllipticSchauder.HolderMollifier`
- `PaperLib.Analysis.ParabolicEllipticSchauder.InteriorLift`
- `PaperLib.Analysis.ParabolicEllipticSchauder.LocalGradientHolder`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannApprox`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannEnergy`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannNormal`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannPartition`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannRegularity`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauder` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.InitialApprox`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.InteriorBootstrap`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.InteriorSmoothing`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.MaximumPrinciple`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.ParabolicInterpolation`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.TemporalGluing`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannWeak`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NormalExtension`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NormalLift`
- `PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicPullback`
- `PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicRegularizer`
- `PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicStepping`
- `PaperLib.Analysis.ParabolicEllipticSchauder.ReflectedCoeffs`
- `PaperLib.Analysis.ParabolicEllipticSchauder.ScaledAvg`
- `PaperLib.Analysis.ParabolicEllipticSchauder.ScreenedNormExt`
- `PaperLib.Analysis.ParabolicEllipticSchauder.SlabBridge`
- `PaperLib.Analysis.ParabolicEllipticSchauder.Stationary`
- `PaperLib.Analysis.ParabolicEllipticSchauder.StraightenedCutoff`
- `PaperLib.Analysis.ParabolicEllipticSchauder.TimeShift`
- `PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallDomain`
- `PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallWitness`
- `PaperLib.Analysis.ParabolicEllipticSchauder.VerticalAntiderivative`
- `PaperLib.Analysis.ParabolicEllipticSchauder.WholeSpaceUniqueness`
- `PaperLib.Analysis.Viscosity.HamiltonJacobi`
- `PaperLib.Analysis.Viscosity.NonautonomousHamiltonJacobi` (imported directly by ReactionDiffusionLib)
- `PaperLib.Analysis.Viscosity.Semijet`
- `PaperLib.Combinatorics.Digraph.Basic`
- `PaperLib.Combinatorics.Digraph.Connectivity`
- `PaperLib.Combinatorics.Digraph.WeightedLaplacian`
- `PaperLib.Dynamics.AubryMather.Legendre` (imported directly by ReactionDiffusionLib)
- `PaperLib.Dynamics.FixedPoints.ANRIndex`
- `PaperLib.Dynamics.FixedPoints.Defs`
- `PaperLib.Dynamics.FixedPoints.DyadicIndex`
- `PaperLib.Dynamics.FixedPoints.EuclideanDegree`
- `PaperLib.Dynamics.FixedPoints.FixedPointIndex`
- `PaperLib.Dynamics.FixedPoints.IndexPullback`
- `PaperLib.Dynamics.FixedPoints.IntervalDegree`
- `PaperLib.Dynamics.FixedPoints.KuhnSimplex`
- `PaperLib.Dynamics.FixedPoints.LeraySchauderIndex`
- `PaperLib.Dynamics.FixedPoints.Linearization`
- `PaperLib.Dynamics.FixedPoints.NeighborhoodRetract`
- `PaperLib.Dynamics.FixedPoints.OstrowskiStability`
- `PaperLib.Dynamics.FixedPoints.ProductDegree`
- `PaperLib.Dynamics.FixedPoints.ProductDomain`
- `PaperLib.Dynamics.FixedPoints.ProductSperner`
- `PaperLib.Dynamics.FixedPoints.RealDegree`
- `PaperLib.Dynamics.Hamiltonian.LaxOleinik.Basic`
- `PaperLib.Dynamics.PeriodicPts.HomotopyPeriodicTrace`
- `PaperLib.LinearAlgebra.Charpoly.FaddeevLeVerrier`
- `PaperLib.LinearAlgebra.Charpoly.PrincipalMinor`
- `PaperLib.LinearAlgebra.End.Projective`
- `PaperLib.LinearAlgebra.End.RankOne`
- `PaperLib.LinearAlgebra.Matrix.Adjugate`
- `PaperLib.LinearAlgebra.Matrix.ConsensusProjection`
- `PaperLib.LinearAlgebra.Matrix.DiagDominant`
- `PaperLib.LinearAlgebra.Matrix.MMatrix`
- `PaperLib.LinearAlgebra.Matrix.Metzler`
- `PaperLib.LinearAlgebra.Matrix.MetzlerPerron`
- `PaperLib.LinearAlgebra.Matrix.MetzlerSpectral`
- `PaperLib.LinearAlgebra.Matrix.NonnegCyclic`
- `PaperLib.LinearAlgebra.Matrix.PMatrix`
- `PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit`
- `PaperLib.LinearAlgebra.Matrix.PerronReducible`
- `PaperLib.LinearAlgebra.Matrix.Substochastic`
- `PaperLib.LinearAlgebra.Projective.DualBasis`
- `PaperLib.Meta.Megatheorem`
- `PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric`
- `PaperLib.Topology.Algebra.OrbitSpaceCompact.ProperProjection`
- `PaperLib.Topology.Covering.Degree`
- `PaperLib.Topology.Covering.DoubleCover`
- `PaperLib.Topology.Covering.FiberProduct`
- `PaperLib.Topology.Covering.Section`
- `PaperLib.Topology.FixedPoint.FanGlicksberg`
- `PaperLib.Topology.FixedPoint.Himmelberg`
- `PaperLib.Topology.FixedPoint.Kakutani`
- `PaperLib.Topology.FixedPoint.KyFanEquilibrium`
- `PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract`
- `PaperLib.Topology.InfiniteDimensionalManifolds.NeighborhoodRetract`
- `PaperLib.Topology.MetricSpace.McShaneWhitney` (imported directly by ReactionDiffusionLib)
- `PaperLib.Topology.Metrizable.HilbertCube`

## Re-syncing

1. Check out formal-papers at the new commit `C` (or use a clone that has it).
2. Recompute the closure: start from every `import PaperLib.…` in `ReactionDiffusionLib/**/*.lean`
   and follow the `import PaperLib.…` lines of the module headers read with
   `git show C:<path>` (never from a working tree with local modifications).
3. Replace `vendor/PaperLib/PaperLib/` by `git archive C LICENSE <paths> | tar -x -C vendor/PaperLib`,
   and check each file with `git hash-object` against `git rev-parse C:<path>`.
4. Update the commit above, the module list, the Lean options and the Mathlib/Tau Ceti requirements
   in `lakefile.toml` (from formal-papers' `lakefile.toml` and `lake-manifest.json` at `C`).
5. Run `scripts/check.sh`: the library pins of `frozen-manifest.json` must still match (a drift
   needs an author ruling).
