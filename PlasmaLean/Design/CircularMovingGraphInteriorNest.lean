/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorWind

/-! # Core confinement by the winding of a launch section -/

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
variable {R z : ℝ → ℝ → ℝ} {ι ε : ℝ} {B : Space → Space}

private theorem cyl_eq (x φ y : ℝ) : cylPoint x φ y = Axis.position φ (x-1) y := by
  simpa using cyl_position φ (x-1,y)

private theorem section_radius (tor : FieldTorus B R z ι) (x φ : ℝ) :
    torusRadius R z (x,φ) = √((R x φ-1)^2+(z x φ)^2) := by
  change Metric.infDist (cylPoint _ _ _) _ = _
  rw [cyl_eq]
  exact axis_distance φ (R x φ-1,z x φ) (by simpa using tor.R_pos x φ)


theorem section_winds (tor : FieldTorus B R z ι)
    (w : Winds (sectionPoint R z 0)) (lo : ∀ q, 0 < torusRadius R z q)
    (t : ℝ) : Winds (sectionPoint R z t) := by
  refine Winds.deform (G := fun q => sectionPoint R z q.2 q.1)
    ((tor.continuous_R.sub continuous_const).prodMk tor.continuous_z)
    (fun x y => by simp [sectionPoint,tor.per_θ_R,tor.per_θ_z]) ?_ w t
  rintro ⟨x,y⟩ e
  have a : R x y - 1 = 0 := congrArg Prod.fst e
  have b : z x y = 0 := congrArg Prod.snd e
  have h := lo (x,y)
  simp [section_radius tor,a,b] at h

private theorem wound_path_radius (tor : FieldTorus B R z ι)
    (wind : Winds (sectionPoint R z 0)) (lo : ∀ q, 0 < torusRadius R z q)
    {γ : ℝ → Euclid3} (cg : Continuous γ) (start : γ 0 = circle 0)
    (dom : ∀ t, γ t ∈ domain) (off : ∀ t, γ t ∉ range (torusMap R z)) (t : ℝ) :
    ∃ q, Metric.infDist (γ t) mirrorAxis < torusRadius R z q := by
  obtain ⟨φ,u,cφ,cu,eq⟩ := path_angle cg dom
  obtain ⟨θ,ct,shift,polar⟩ := section_winds tor wind lo (φ 0)
  let f : ℝ × ℝ → ℂ := fun q => ⟨R q.1 (φ q.2)-1,z q.1 (φ q.2)⟩
  let w : ℝ → ℂ := fun t => ⟨(u t).1,(u t).2⟩
  have c : Continuous (fun q : ℝ × ℝ => (q.1,φ q.2)) := by fun_prop
  have cf : Continuous f := Complex.continuous_ofReal.comp
    ((tor.continuous_R.comp c).sub continuous_const) |>.add
      ((Complex.continuous_ofReal.comp (tor.continuous_z.comp c)).mul continuous_const) |>.congr
        (fun q => Complex.re_add_im (f q))
  have cw : Continuous w := Complex.continuous_ofReal.comp cu.fst |>.add
    ((Complex.continuous_ofReal.comp cu.snd).mul continuous_const) |>.congr
      (fun q => Complex.re_add_im (w q))
  have nw (s : ℝ) : ‖w s‖ = Metric.infDist (γ s) mirrorAxis := by
    rw [(eq s).2.2,Complex.norm_def,Complex.normSq_apply]
    simp [w,sq]
  have init : w 0 = 0 := norm_eq_zero.mp (by rw [nw,start,circle_zero_distance])
  have rep (x s : ℝ) : f (x+2*π,s) = f (x,s) := by
    simp [f,tor.per_θ_R,tor.per_θ_z]
  have avoid (x s : ℝ) : f (x,s) ≠ w s := by
    intro e
    have ex : R x (φ s)-1 = (u s).1 := congrArg Complex.re e
    have ey : z x (φ s) = (u s).2 := congrArg Complex.im e
    apply off s
    refine ⟨(x,φ s),?_⟩
    change cylPoint (R x (φ s)) (φ s) (z x (φ s)) = γ s
    rw [cyl_eq,ex,ey,(eq s).2.1]
  obtain ⟨x,lt⟩ := moving_winding (θ := θ) cf cw init rep avoid ct shift polar t
  refine ⟨(x,φ t),?_⟩
  rw [← nw,section_radius tor]
  simpa [Complex.norm_def,Complex.normSq_apply,f,sq] using lt

theorem wound_core_outer (tor : FieldTorus B R z ι)
    (wind : Winds (sectionPoint R z 0)) (lo : ∀ q, 0 < torusRadius R z q)
    (ep : 0 < ε) (small : ε < 1)
    (hi : ∀ q, torusRadius R z q < ε) :
    core R z ⊆ {x | Metric.infDist x mirrorAxis < ε} := by
  rintro x ⟨γ,hγ⟩
  by_contra bad
  have out : ε ≤ Metric.infDist x mirrorAxis := le_of_not_gt bad
  let r := fun t => Metric.infDist (γ.extend t) mirrorAxis
  have c : Continuous r := (Metric.continuous_infDist_pt _).comp γ.continuous_extend
  have z0 : r 0 = 0 := by simp [r,circle_zero_distance]
  let S := Icc (0:ℝ) 1 ∩ r ⁻¹' {ε}
  have comp : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage c)
  have hit : ε ∈ r '' Icc 0 1 := intermediate_value_Icc zero_le_one c.continuousOn
    ⟨by rw [z0]; exact ep.le,by simpa [r] using out⟩
  obtain ⟨s,hs,eq⟩ := hit
  obtain ⟨T,⟨ht,b⟩,first⟩ := comp.exists_isMinOn
    (show S.Nonempty from ⟨s,hs,eq⟩) continuous_id.continuousOn
  change r T = ε at b
  have stay (u : ℝ) (hu : u ∈ Icc 0 T) : r u ≤ ε := by
    by_contra! gt
    obtain ⟨v,hv,e⟩ := intermediate_value_Icc hu.1 c.continuousOn
      (show ε ∈ Icc (r 0) (r u) from ⟨z0.le.trans ep.le,gt.le⟩)
    have le : T ≤ v := first (show v ∈ S from ⟨⟨hv.1,hv.2.trans (hu.2.trans ht.2)⟩,e⟩)
    exact gt.ne (by rw [le_antisymm hu.2 (le.trans hv.2),b])
  let τ := fun u : ℝ => max 0 (min u T)
  have mem (u) : τ u ∈ Icc 0 T := ⟨le_max_left _ _,max_le ht.1 (min_le_right _ _)⟩
  have cg : Continuous (fun u => γ.extend (τ u)) := γ.continuous_extend.comp (by unfold τ; fun_prop)
  have start : γ.extend (τ 0) = circle 0 := by simp [τ,ht.1]
  have dom (u) : γ.extend (τ u) ∈ domain := tube_domain small (stay _ (mem u))
  have off (u) : γ.extend (τ u) ∉ range (torusMap R z) := by
    have e := γ.extend_apply (show τ u ∈ Icc 0 1 from Icc_subset_Icc_right ht.2 (mem u))
    rw [e]
    exact hγ _
  obtain ⟨q,lt⟩ := wound_path_radius tor wind lo cg start dom off T
  change r (τ T) < _ at lt
  rw [show τ T = T by simp [τ,ht.1],b] at lt
  exact (hi q).not_ge lt.le


/-- The entire closure lies inside the closed radial tube. -/
theorem wound_closure (tor : FieldTorus B R z ι)
    (wind : Winds (sectionPoint R z 0)) (lo : ∀ q, 0 < torusRadius R z q)
    (ep : 0 < ε) (small : ε < 1) (hi : ∀ q, torusRadius R z q < ε) :
    closure (core R z) ⊆ {x | infDist x mirrorAxis ≤ ε} :=
  closure_minimal (fun _ hx => (show infDist _ mirrorAxis < ε from
    wound_core_outer tor wind lo ep small hi hx).le)
    (isClosed_le (continuous_infDist_pt _) continuous_const)

/-- Compactness upgrades strict surface separation to a closed inner tube. -/
theorem closed_core_inner (tor : FieldTorus B R z ι)
    (lo : ∀ q, ε < torusRadius R z q) :
    {x | infDist x mirrorAxis ≤ ε} ⊆ core R z := by
  obtain ⟨x,⟨u,rfl⟩,min⟩ := tor.isCompact_range_torusMap.exists_isMinOn (range_nonempty _)
    (continuous_infDist_pt (s := mirrorAxis)).continuousOn
  have lower (q) : torusRadius R z u ≤ torusRadius R z q := min (mem_range_self q)
  exact fun _ h => core_inner lower (lt_of_le_of_lt h (lo u))

end Persist
end PlasmaLean.Circular.Construction.Flow
