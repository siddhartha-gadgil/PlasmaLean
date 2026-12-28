/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupSheets

/-! # Estimates on arbitrary detectors -/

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


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


/-- Take any bounded measurable detector and a nonnegative discrepancy.
Only its intersection with the exterior and the fixed layer is charged. -/
theorem detector {Z O S : Set Space} {g : Space → ℝ} {K : ℝ}
    (m : MeasurableSet Z) (f : volume Z ≠ ⊤) (o : MeasurableSet O) (s : MeasurableSet S)
    (i : IntegrableOn g Z) (p : 0 ≤ δ) (k : 0 ≤ K)
    (ex : ∀ z ∉ O, g z = 1) (bd : ∀ z ∈ O, g z ≤ K)
    (a : ∀ᵐ z ∂volume.restrict ((Z ∩ O) \ S), g z ≤ δ) :
    (∫ z in Z, g z) ≤ δ*volume.real Z + K*volume.real (Z ∩ S) + volume.real (Z \ O) := by
  have i₁ : IntegrableOn (fun _ => δ) Z := integrableOn_const f
  have i₂ : IntegrableOn (S.indicator (fun _ => K)) Z := (integrableOn_const f).indicator s
  have i₃ : IntegrableOn (Oᶜ.indicator (fun _ => (1:ℝ))) Z := (integrableOn_const f).indicator o.compl
  refine (integral_mono_ae i ((i₁.add i₂).add i₃) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem m,ae_restrict_of_ae
      ((ae_restrict_iff' ((m.inter o).inter s.compl)).mp a)] with z hz hy
    simp only [Pi.add_apply]
    by_cases zo : z ∈ O
    · rw [indicator_of_notMem (show z ∉ Oᶜ from not_not.mpr zo)]
      by_cases zs : z ∈ S
      · rw [indicator_of_mem zs]; linarith only [p,bd z zo]
      rw [indicator_of_notMem zs,add_zero,add_zero]
      exact hy ⟨⟨hz,zo⟩,zs⟩
    rw [ex z zo,indicator_of_mem (show z ∈ Oᶜ from zo)]
    exact le_add_of_nonneg_left (add_nonneg p (indicator_nonneg (fun _ _ => k) z))
  rw [integral_add' (i₁.add i₂) i₃,integral_add' i₁ i₂,
    setIntegral_indicator s,setIntegral_indicator o.compl,← sdiff_eq,
    setIntegral_const,setIntegral_const,setIntegral_const]
  simp only [smul_eq_mul,mul_one]
  ring

private theorem pair_bound {u w : Cell} {C : ℝ}
    (a : Box C u) (b : Box C w) (i : confined L u) (o : confined L w) :
    ‖u-w‖ ≤ Species.μ.real (allSlots L)*C := by
  apply Supremum.Close.one _ i o
  filter_upwards [a,b] with z hu hw
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hw.1).trans hu.2,(sub_le_self _ hu.1).trans hw.2⟩

theorem gap_ceiling (tr : Traced r u) (cfg : Settings s P P.A P₀ L c)
    (shared : Mild.Column.Shared x y P.A P₀) (hn : 0 ≤ N) (ht : t ∈ Retain.I)
    (z : Space) (hz : z ∈ scaledOuter v (SI.light*Λ)) :
    gap v Λ x y u t z ≤ Species.μ.real (allSlots L)*(P.A+10*N) := by
  by_cases i : z ∈ scaledInner v (SI.light*Λ)
  · rw [(gap_values z).1 i]
    have ref := cfg.ref shared.inner le_rfl
    exact pair_bound (tr.box _ _) ((Supremum.plasma_benchmark ref shared hn).box t ht)
      (tr.support _ _) (ref.cap t ht)
  rw [(gap_values z).2.1 i hz]
  have ref := cfg.ref shared.outer le_rfl
  apply pair_bound (tr.box _ _) _ (tr.support _ _) (ref.cap t ht)
  filter_upwards [(inventory y).cell_ae t] with w d
  rw [d]
  exact Icc_subset_Icc_right (le_add_of_nonneg_right (mul_nonneg (by norm_num) hn))
    (shared.outer.density t ht w)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
