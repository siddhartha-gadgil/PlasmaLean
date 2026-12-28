/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationPatch

/-! # Local phase agreement on almost all time slices -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace CompleteRun

theorem identify (r : ReferenceCell a s P T L Y V')
    {g : Fin 6 → Spacetime → Space → ℝ} {z : Spacetime}
    (t : z.fst ∈ Icc 0 T)
    (eq : ∀ i, ∀ᵐ p ∂Average.ν L, g i z p = Y i (z.fst,p)) :
    cellsOf L g z = V' z.fst := by
  let f := crop L (Function.uncurry fun i => g i z)
  have a : f =ᵐ[Species.μ] ⇑(V' z.fst) := by
    apply all_species_ae
    intro i
    filter_upwards [(ae_restrict_iff' measurableSet_closedBall).mp (eq i),
      species_ae (r.cap _ t) i,species_ae (r.agrees _ t) i] with p m h j
    by_cases l : p ∈ closedBall (0:Space) L
    · rw [j]
      exact (indicator_of_mem (show (i,p) ∈ allSlots L from ⟨mem_univ _,l⟩)
        (Function.uncurry fun i => g i z)).trans (m l)
    exact (indicator_of_notMem (show (i,p) ∉ allSlots L from fun y => l y.2)
      (Function.uncurry fun i => g i z)).trans (h l).symm
  have j := (L1.integrable_coeFn (V' z.fst)).congr a.symm
  rw [cellsOf,cellOf,dite_eq_left j]
  exact Lp.ext (j.coeFn_toL1.trans a)

variable (d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol)

/-- The weak limit agrees with the given radial cell on a unit ball if
all the approximations converge there in the local square integral. -/
theorem patch_cells (g : Every.Traces a.p P masses (charges e) rate T L (Λ*R+T) (P.A+T*N)
      d.g (d.run 0).w (d.run 0).u₀ (H ∘ Dilation.back Λ) d.J u)
    (r : ReferenceCell a s P T L Y V') (m : 0 ≤ M)
    (bd : ∀ t ∈ Icc 0 T, ∀ z, value Y t z ∈ Icc 0 M)
    {Z : ℕ → ℝ} (zero : Tendsto Z atTop (𝓝 0))
    (cost : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      phaseDistance 0 b 1 ((d.run n).f t) Y t ≤ Z n) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (ball b 1), u t x = V' t := by
  have j : ∀ᵐ z ∂volume.restrict (Discrepancy.window T b 1), cellsOf L d.g z = V' z.fst := by
    filter_upwards [ae_all_iff.mpr (d.patch r m bd zero cost),ae_restrict_mem window_meas] with z h s
    exact identify r (Ioo_subset_Icc_self s.1) h
  have j' := window_preserves.quasiMeasurePreserving.ae j
  filter_upwards [Measure.ae_ae_of_ae_prod j',
    ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) g.slices] with t w z
  filter_upwards [w,ae_restrict_of_ae z] with x h k
  exact k.trans h

end CompleteRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
