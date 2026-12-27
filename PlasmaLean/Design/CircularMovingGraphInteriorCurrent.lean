/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphInteriorSuspend
public import PlasmaLean.Theory.Fields.FormConvexRegion
public import PlasmaLean.Design.CircularAxisDistance


/-! # Zero enclosed current on realized interior field tori -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist

open CoilControl SmoothBoundary
open scoped Classical

namespace InteriorSeed
variable {p : Poly} {i o : InteriorSeed p} {B : Space → Space}
  {R z S w : ℝ → ℝ → ℝ} {V : Set Space} {d : ℝ}

/-- Loop regularity and zero enclosed current for every section angle.
Each meridian lies in a convex vacuum neighborhood of a transverse disk. -/
theorem RealizedTorus.loop (t : i.RealizedTorus B R z)
    (vac : VacuumField V B) (pd : 0 < d) (sub : cthickening d mirrorAxis ⊆ V)
    (inside : range (Forms.torusMap R z) ⊆ cthickening d mirrorAxis) (φ : ℝ) :
    ContDiff ℝ 1 (fun θ => R θ φ) ∧ ContDiff ℝ 1 (fun θ => z θ φ) ∧
      (∀ θ, ContinuousAt B (poloidalLoop R z φ θ)) ∧
      ∀ μ : ℝ, loopCurrent μ B R z φ = 0 := by
  have cr : ContDiff ℝ 1 (fun θ => R θ φ) :=
    (t.emb.contDiff_R.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp
      (contDiff_id.prodMk contDiff_const)
  have cz : ContDiff ℝ 1 (fun θ => z θ φ) :=
    (t.emb.contDiff_z.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp
      (contDiff_id.prodMk contDiff_const)
  have ax : circle φ ∈ mirrorAxis := by
    rw [← bandAxis_range]
    exact ⟨φ/(2*π),by rw [bandAxis,mul_div_cancel₀ _ two_pi_pos.ne']⟩
  have inc : closedBall (circle φ) d ⊆ V :=
    fun _ h => sub (mem_cthickening_of_dist_le _ _ _ _ ax h)
  obtain ⟨r,pr,hr⟩ := (isCompact_closedBall (circle φ) d).exists_cthickening_subset_open
    vac.isOpen inc
  have cv := (convex_closedBall (circle φ) d).thickening r
  have v := vac.mono isOpen_thickening ((thickening_subset_cthickening _ _).trans hr)
  have mem (θ : ℝ) : poloidalLoop R z φ θ ∈ thickening r (closedBall (circle φ) d) := by
    apply self_subset_thickening pr
    have u := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (mem_cthickening_iff.mp (inside (mem_range_self (θ,φ))))
    rw [ENNReal.toReal_ofReal pd.le] at u
    change infDist (Forms.torusMap R z (θ,φ)) mirrorAxis ≤ d at u
    change dist (Forms.torusMap R z (θ,φ)) (circle φ) ≤ d
    have e : Forms.torusMap R z (θ,φ) = Axis.position φ (R θ φ-1) (z θ φ) := by
      unfold Forms.torusMap
      simpa using cyl_position φ (R θ φ-1,z θ φ)
    rw [e,axis_distance φ (R θ φ-1,z θ φ) (by simpa using t.field.R_pos θ φ)] at u
    have sq := axis_dist_sq φ φ (R θ φ-1,z θ φ)
    simp only [sub_self,cos_zero,mul_zero,add_zero] at sq
    rw [← sq,Real.sqrt_sq dist_nonneg] at u
    rw [e]
    exact u
  refine ⟨cr,cz,fun θ => v.contDiffOn.continuousOn.continuousAt (v.isOpen.mem_nhds (mem θ)),?_⟩
  intro μ
  apply VacuumField.loopCurrent_eq_zero_of_convex
    (U := ⟨thickening r (closedBall (circle φ) d),isOpen_thickening⟩) μ cv v (fun θ _ => mem θ)
    (contDiff_poloidalLoop cr cz).contDiffOn
  obtain ⟨h₁,h₂⟩ := t.field.closed φ
  rw [poloidalLoop,poloidalLoop,h₁,h₂]

/-- Clause C1 for the realized pair at arbitrary independent loop angles. -/
theorem current_pair (ti : i.RealizedTorus B R z) (to' : o.RealizedTorus B S w)
    (vac : VacuumField V B) (pd : 0 < d) (sub : cthickening d mirrorAxis ⊆ V)
    (si : range (Forms.torusMap R z) ⊆ cthickening d mirrorAxis)
    (so : range (Forms.torusMap S w) ⊆ cthickening d mirrorAxis)
    (hi : IotaOnTorus B R z i.ι) (ho : IotaOnTorus B S w o.ι)
    (μ φ ψ : ℝ) (pm : 0 < μ) :
    EmbeddedCurrentFreeTransform μ B {⟨R,z,i.ι,φ⟩,⟨S,w,o.ι,ψ⟩} 0 (1/3) := by
  obtain ⟨r₁,z₁,c₁,j₁⟩ := ti.loop vac pd sub si φ
  obtain ⟨r₂,z₂,c₂,j₂⟩ := to'.loop vac pd sub so ψ
  have lo₁ : 1/3 ≤ |i.ι| := i.tor.2.2.2.2.2.1
  have lo₂ : 1/3 ≤ |o.ι| := o.tor.2.2.2.2.2.1
  refine ⟨⟨pm,insert_nonempty _ _,by norm_num,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · first | exact hi | exact r₁ | exact z₁ | exact c₁ | exact lo₁ | exact ti.emb |
        exact (abs_eq_zero.mpr (j₁ μ)).le
    · rw [mem_singleton_iff.mp hx]
      first | exact ho | exact r₂ | exact z₂ | exact c₂ | exact lo₂ | exact to'.emb |
        exact (abs_eq_zero.mpr (j₂ μ)).le

end InteriorSeed

/-- On the open plasma core the piecewise physical field inherits
vacuum regularity from the interior representative. -/
theorem TraceVacuum.vacuum_field_core {l : ℝ} {K : Set Space} {n : ℕ} {j : CoilControl.Jet K n}
    {a b d e : AnglePoint → Space} (v : TraceVacuum l j a b d e) (H : Space → Space)
    (vac : VacuumField (core v.R v.z) v.F) : VacuumField (core v.R v.z) (v.field H) := by
  have h : EqOn (v.field H) v.F (core v.R v.z) := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have eq (x) (hx : x ∈ core v.R v.z) : v.field H =ᶠ[𝓝 x] v.F :=
    Filter.mem_of_superset (v.dom.oi.mem_nhds hx) h
  refine ⟨vac.isOpen,vac.contDiffOn.congr h,?_,?_⟩
  · intro x hx
    rw [fieldDiv,(eq x hx).fderiv_eq,← fieldDiv,vac.div_eq_zero x hx]
  · intro x hx
    rw [fieldCurl,(eq x hx).fderiv_eq,← fieldCurl,vac.curl_eq_zero x hx]

end Persist
end PlasmaLean.Circular.Construction.Flow
