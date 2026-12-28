/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialObstructionReal

/-! # The released magnetic field cannot be stationary throughout the vessel

The statement concerns stationarity of this launch, even allowing a null
exceptional set which depends on time. It is compatible with exact persistence
in the quiet core and does not rule out evolving states or singular sources.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {P₀ R N Q L : ℝ} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


variable {Λ : ℝ} {s : Sensors}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

open Pulse PhaseData Spatial Cuts

variable {ε C : ℝ} (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
open Kirchhoff

namespace MeteredRun

theorem projection_of_fixed (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (he : 0 < ε) (pl : 0 < Λ) {t : ℝ} (ht : t ∈ Icc 0 10)
    (inc : cthickening t (Dilation.back Λ ⁻¹' closure (core v.S v.w)) ⊆
      Dilation.back Λ ⁻¹' W)
    (h : r.system.B t =ᵐ[volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' W)] r.system.B 0) :
    let u := (r.run.run 0).u₀
    let w := forced u (fun s => -r.run.J s) t
    w - reverse w = u + u := by
  intro u w
  refine projection (r.orbit_real ht) ((r.run.run 0).nominal.2.2.1.mono
    fun _ e => ⟨_,e⟩) ?_
  have m : QuasiMeasurePreserving (fun z : Space => SI.light • z) volume volume :=
    Measure.quasiMeasurePreserving_smul volume light_pos.ne'
  have md := wall.wall.op.measurableSet.preimage (show Measurable (Dilation.back (SI.light*Λ))
    by unfold Dilation.back; fun_prop)
  have hz : (0:ℝ) ∈ Icc 0 10 := by constructor <;> norm_num
  filter_upwards [r.run.exterior_wave wall pl ht,
    m.ae (r.certified.fields t ht),m.ae (r.certified.fields 0 hz),
    m.ae ((ae_restrict_iff' md).mp h)] with z out a b c
  by_cases d : z ∈ cthickening t (Dilation.back Λ ⁻¹' closure (core v.S v.w))
  · have l : Spatial.back (SI.light • z) = z := inv_smul_smul₀ light_pos.ne' _
    have j : Dilation.back (SI.light*Λ) (SI.light • z) ∈ W := by
      rw [← CompleteRun.scale_back,l]
      exact inc d
    have f := (a j).2.symm.trans ((c j).trans (b j).2)
    simp only [l,MaxwellGroup.initial] at f
    exact add_right_cancel (smul_right_injective _ (magnetic_positive he).ne' f)
  rw [out d]

/-- On every positive prefix there is a nonempty open set of times when
the SI magnetic field differs from the launch on a positive-volume part
of the vessel. No lower bound on the size of the difference is implied. -/
theorem magnetic_change (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (hp : 0 < μ) (pq : p₂ < p₁) (he : 0 < ε) (pl : 0 < Λ)
    {T : ℝ} (pt : 0 < T) (ten : T ≤ 10) :
    ∃ I : Set ℝ, IsOpen I ∧ I.Nonempty ∧ I ⊆ Ioo 0 T ∧ ∀ t ∈ I,
      ¬ (r.system.B t =ᵐ[volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' W)] r.system.B 0) := by
  let D := Dilation.back Λ ⁻¹' closure (core v.S v.w)
  have cp : IsCompact D := by
    let e := (Homeomorph.smulOfNeZero Λ pl.ne' : Space ≃ₜ Space)
    have z : D = e '' closure (core v.S v.w) := by
      rw [e.image_eq_preimage_symm]
      rfl
    rw [z]
    exact v.dom.co.image e.continuous
  have op := wall.wall.op.preimage (show Continuous (Dilation.back Λ)
    by unfold Dilation.back; fun_prop)
  obtain ⟨h,ph,sub⟩ := cp.exists_cthickening_subset_open op (preimage_mono wall.gap)
  let u := (r.run.run 0).u₀
  let Y := forced u (fun s => -r.run.J s)
  have co : Continuous Y := r.run.whole.continuous
  let I := {t | Y t - reverse (Y t) ≠ u + u}
  have oI : IsOpen I :=
    (isClosed_eq (co.sub (reverse.continuous.comp co)) continuous_const).isOpen_compl
  have pos := lt_min pt ph
  have q : ¬ ∀ t ∈ Icc (0:ℝ) (min T h / 2), Y t - reverse (Y t) = u + u :=
    GraphMetric.Obstruction.no_fixed wall hp pq pl (half_pos pos) r.run.whole.timeInt.neg
      (r.run.run 0).nominal.2.2.1 (r.run.run 0).nominal.2.2.2 (r.run.run 0).nominal.1.2.2
  push Not at q
  obtain ⟨s,hs,ne⟩ := q
  have ns : 0 < s := by
    refine lt_of_le_of_ne hs.1 fun z => ?_
    subst s
    exact ne (r.projection_of_fixed wall he pl (by constructor <;> norm_num)
      ((cthickening_mono ph.le D).trans sub) EventuallyEq.rfl)
  refine ⟨I ∩ Ioo 0 (min T h),oI.inter isOpen_Ioo,
    ⟨s,ne,ns,hs.2.trans_lt (half_lt_self pos)⟩,?_,?_⟩
  · exact inter_subset_right.trans (Ioo_subset_Ioo le_rfl (min_le_left _ _))
  intro t ht e
  obtain ⟨b,c⟩ := lt_min_iff.mp ht.2.2
  exact ht.1 (r.projection_of_fixed wall he pl ⟨ht.2.1.le,b.le.trans ten⟩
    ((cthickening_mono c.le D).trans sub) e)

end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
