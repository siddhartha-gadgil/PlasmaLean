/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGeometry

/-! # Alignment of the central suspension with its prescribed labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {B : Plane → Space} {t x r b : ℝ} {g : Plane → ℝ} {V : Set Space} {W : Space → Space}

theorem swept_align (d : SectionWitness F R z ι)
    (h : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (a : WindingTrace (torusMap R z) B t x r b) (pr : 0 < r)
    (vac : VacuumField V W) (cov : range (torusMap R z) ⊆ V)
    (val : ∀ q, W (torusMap R z q) = a.X q)
    (ag : AnalyticOnNhd ℝ g univ) (right : ∀ q : Plane, a.A (g q,q.2) = q.1)
    (left : ∀ q : Plane, g (a.A q,q.2) = q.1)
    (Z : ℝ → Plane) (eq : ∀ s, Z s = sectionOf R z g (-s)) :
    sweptMap W Z (offset d x) d.k = torusMap R z ∘ relabel g := by
  funext q
  obtain ⟨y,φ⟩ := q
  let w := turnAngle φ
  let s := d.k*φ-y-w*(d.k-x)
  have path := winding_path h ak a pr ag right vac cov val (-s)
  have tr : track W (Z s) w = slice R z (relabel g (-s+w*x,w)) := by
    rw [eq]
    exact track_eq path (Ioo_subset_Icc_self (turn_open φ))
  obtain ⟨px,pu⟩ := label_periods a right left
  have tor := h.2.1 1 one_pos
  have p₁ : Function.Periodic (fun l => slice R z (relabel g (l,w))) (2*π) := by
    intro l
    simp [slice,relabel,px,tor.per_θ_R,tor.per_θ_z]
  have p₂ : Function.Periodic (fun u => slice R z (relabel g (y,u))) (2*π) := by
    intro u
    simp [slice,relabel,pu,tor.per_φ_R,tor.per_φ_z]
  have e : -s+w*x = y-(d.k * toIcoDiv two_pi_pos 0 φ) • (2*π) := by
    unfold s w turnAngle toIcoMod
    simp only [zsmul_eq_mul,Int.cast_mul]
    ring
  have red : track W (Z s) w = slice R z (relabel g (y,φ)) := by
    rw [tr,e]
    exact (p₁.sub_zsmul_eq (x := y) (d.k * toIcoDiv two_pi_pos 0 φ)).trans (p₂.sub_zsmul_eq (toIcoDiv two_pi_pos 0 φ))
  unfold sweptMap torusMap
  simp only [offset,mul_div_cancel_left₀ _ two_pi_pos.ne',suspend,Function.comp_apply]
  rw [red,cyl_position]
  exact point_slice R z (relabel g (y,φ))

theorem swept_phase (d : SectionWitness F R z ι) (inside : ∀ u, d.Z u ∈ F.LaunchDomain)
    (h : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (a : WindingTrace (torusMap R z) B t x r b) (pr : 0 < r)
    (vac : VacuumField V W) (cov : range (torusMap R z) ⊆ V)
    (val : ∀ q, W (torusMap R z q) = a.X q)
    (ag : AnalyticOnNhd ℝ g univ) (right : ∀ q : Plane, a.A (g q,q.2) = q.1)
    (left : ∀ q : Plane, g (a.A q,q.2) = q.1)
    (irr : Irrational (offset d x / (2*π))) {Z : ℝ → Plane}
    (cz : Continuous Z) (pz : Function.Periodic Z (2*π)) (rz : range Z = range d.Z)
    (ret : ∀ s, back W (2*π) (Z s) = Z (s+offset d x)) :
    ∃ θ : ℝ, ∀ s, Z s = sectionOf R z g (-s+θ) := by
  have m : Z 0 ∈ range d.Z := rz ▸ mem_range_self (f := Z) 0
  rw [← slice_range d inside] at m
  obtain ⟨u,hu⟩ := m
  let θ := a.A (u,0)
  let Y := fun s => sectionOf R z g (-s)
  have init : Z 0 = Y (-θ) := by
    unfold Y sectionOf θ
    rw [neg_neg,left (u,0)]
    exact hu.symm
  have cy : Continuous Y :=
    (continuous_iff_continuousAt.mpr fun s =>
      (section_regular h ak a ag right s).1.continuousAt).comp continuous_id.neg
  have tor := h.2.1 1 one_pos
  have px := (label_periods a right left).1
  have per : Function.Periodic (sectionOf R z g) (2*π) := by
    intro s
    simp [sectionOf,slice,px,tor.per_θ_R,tor.per_θ_z]
  have py : Function.Periodic Y (2*π) := by
    intro s
    unfold Y
    rw [neg_add',per.sub_eq]
  have ry (s) : back W (2*π) (Y s) = Y (s+offset d x) := by
    unfold Y
    rw [return_label h ak a pr vac cov val ag right left,
      show -(s+offset d x) = (-s+2*π*x) - d.k • (2*π) by rw [offset,zsmul_eq_mul]; ring,
      per.sub_zsmul_eq]
  refine ⟨θ,fun s => ?_⟩
  have e := orbit_equal irr cz cy pz py ret ry init s
  rw [zero_add] at e
  rw [e]
  unfold Y
  congr 1
  ring

theorem swept_labels (d : SectionWitness F R z ι) (inside : ∀ u, d.Z u ∈ F.LaunchDomain)
    (h : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (a : WindingTrace (torusMap R z) B t x r b) (pr : 0 < r)
    (vac : VacuumField V W) (cov : range (torusMap R z) ⊆ V)
    (val : ∀ q, W (torusMap R z q) = a.X q)
    (irr : Irrational (offset d x / (2*π))) {Z : ℝ → Plane}
    (cz : Continuous Z) (pz : Function.Periodic Z (2*π)) (rz : range Z = range d.Z)
    (ret : ∀ s, back W (2*π) (Z s) = Z (s+offset d x)) :
    ∃ (a' : WindingTrace (torusMap R z) B t x r b) (g : Label), a'.X = a.X ∧
      AnalyticOnNhd ℝ g univ ∧ (∀ q : Plane, a'.A (g q,q.2) = q.1) ∧
      (∀ q : Plane, g (a'.A q,q.2) = q.1) ∧
      sweptMap W Z (offset d x) d.k = torusMap R z ∘ relabel g := by
  obtain ⟨g,ag,right,left⟩ := labels a
  obtain ⟨θ,eq⟩ := swept_phase d inside h ak a pr vac cov val ag right left irr cz pz rz ret
  have der (q : Plane) : fderiv ℝ (fun u => a.A u - θ) q = fderiv ℝ a.A q := by
    rw [fderiv_sub_const]
  let a' : WindingTrace (torusMap R z) B t x r b := { a with
    A := fun u => a.A u - θ
    aa := fun u hu => (a.aa u hu).sub analyticAt_const
    px := fun s u => by rw [a.px]; ring
    pu := fun s u => by rw [a.pu]
    jac := fun q => by rw [der]; exact a.jac q
    flow := fun q => by rw [der]; exact a.flow q }
  let g' : Label := fun q => g (q.1+θ,q.2)
  have an : AnalyticOnNhd ℝ g' univ := by
    intro q _
    have e : AnalyticAt ℝ (fun p : Plane => (p.1+θ,p.2)) q := by
      have j : AnalyticAt ℝ (fun p : Plane => p.1+θ) q :=
        analyticAt_fst.add (analyticAt_const (v := θ))
      exact j.prod analyticAt_snd
    exact (ag _ (mem_univ _)).comp e
  have ri (q : Plane) : a'.A (g' q,q.2) = q.1 := by
    change a.A (g (q.1+θ,q.2),q.2) - θ = q.1
    rw [right (q.1+θ,q.2),add_sub_cancel_right]
  have le (q : Plane) : g' (a'.A q,q.2) = q.1 := by
    change g (a.A q - θ + θ,q.2) = q.1
    rw [sub_add_cancel,left]
  exact ⟨a',g',rfl,an,ri,le,swept_align d h ak a' pr vac cov val an ri le Z eq⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
