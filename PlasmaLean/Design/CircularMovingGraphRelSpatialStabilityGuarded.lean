/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityGuard

/-! # The discrepancy vanishes on every protected cut at every time -/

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

variable {η z : ℝ}

/-- An upper limit on the protected volume fraction fixed in
reference coordinates, independently of the moving vessel boundary. -/
def Fits (v : TraceVacuum l j A₀ B₀ D₀ E₀) (η : ℝ) : Prop :=
  η ∈ Ioc (0:ℝ) 1 ∧ 4*η*volume.real (core v.S v.w) ≤ volume.real (core v.R v.z)

theorem Survey.buffer (q : Survey v W B d D Λ) (pl : 1 ≤ SI.light*Λ) (h : Fits v η) :
    q.Z η ⊆ Dilation.back (SI.light*Λ) ⁻¹' B := by
  apply q.tested.cuts.small _ (Ioc_subset_Icc_self h.1)
  have p := zero_lt_one.trans_le pl
  rw [q.tested.volume_eq,Dilation.volume_scale p v.dom.oo.measurableSet,
    Dilation.volume_scale p v.dom.oi.measurableSet]
  have y := mul_le_mul_of_nonneg_left (increment_mem pl).2
    (mul_nonneg h.1.1.le (mul_nonneg (pow_pos p 3).le
      (measureReal_nonneg (μ:=volume) (s:=core v.S v.w))))
  linarith only [y,mul_le_mul_of_nonneg_left h.2 (pow_pos p 3).le]

theorem Guard.exact (k : Guard q η r) (fit : Fits v η) (p : 1 ≤ SI.light*Λ)
    (clear : ∀ z ∈ Dilation.back Λ ⁻¹' B,
      z ∈ scaledInner v Λ ∧
      z ∉ cthickening 13 (frontier (scaledInner v Λ)) ∧
      z ∉ cthickening 13 (frontier (scaledOuter v Λ)))
    (g : Traced r u) (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (ch : Continuous H) (sg : Sample.Singular L rate) (pl : 0 < Λ)
    (pm : 0 ≤ P.A+10*N) (s₀ : Settings s P M P' L c) (h : Column.Shared x y M P')
    (ht : t ∈ Retain.I) :
    ∀ᵐ w ∂volume.restrict (q.Z η), gap v Λ x y u t w = 0 := by
  have m := q.buffer p fit
  have v₀ (z : Space) (l : SI.light • z ∈ q.Z η) : z ∈ Dilation.back Λ ⁻¹' B := by
    have j := m l
    rw [← CompleteRun.scale_preimage,mem_preimage,Dilation.back,inv_smul_smul₀
      Spatial.light_pos.ne'] at j
    exact j
  let Z := (fun w : Space => SI.light • w) ⁻¹' q.Z η
  have j := CompleteRun.patch_cover (D:=Z) (q:=fun w => u t w = (inventory x).cell t)
    (fun z hz => (k z hz).center g wall ch sg pl pm s₀ h (clear z (v₀ z hz)).2.1
      (clear z (v₀ z hz)).2.2 (clear z (v₀ z hz)).1 t ht)
  have a : QuasiMeasurePreserving (Dilation.back SI.light) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero Spatial.light_pos.ne')
  filter_upwards [ae_restrict_of_ae (a.ae j),ae_restrict_mem
    (q.tested.cuts.reg _ (Ioc_subset_Icc_self fit.1)).op.measurableSet] with w j t₀
  have l : SI.light • Dilation.back SI.light w ∈ q.Z η := by
    rwa [Dilation.back,smul_inv_smul₀ Spatial.light_pos.ne']
  have a : w ∈ scaledInner v (SI.light*Λ) := by
    unfold scaledInner
    rw [← CompleteRun.scale_preimage]
    exact (clear _ (v₀ _ l)).1
  rw [(gap_values w).1 a,show Operation.restore u t w = (inventory x).cell t from j l,
    sub_self,norm_zero]

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
