/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGeometry

/-! # Uniform real domains and shifted discriminant margins -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set

namespace MetricData

structure RealBounds (g : MetricData) (F : Label) (δ B : ℝ) : Prop where
  ca : Continuous g.a
  cb : Continuous g.b
  cc : Continuous g.c
  ce : Continuous g.e
  pos : ∀ z, 0 < g.c z
  top : ∀ z, g.c z ≤ B
  energy : ∀ z, g.e z ≤ B
  determinant : ∀ z, g.det z ∈ Icc δ B
  momentum : ∀ z, |fderiv ℝ F z (1,0)| ≤ B
  margin : ∀ z, δ^2 ≤ g.disc 0 z (fderiv ℝ F z (1,0))

variable {δ B : ℝ} {g : MetricData} {F : Label}

theorem RealBounds.bounds (h : g.RealBounds F δ B) (pd : 0 < δ) (pb : 0 < B)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    g.Bounds t (B+2) (δ*(δ^2/B)) (B*(B+2)) := by
  have det (z) := pd.trans_le (h.determinant z).1
  have lo (z) : δ^2/B ≤ g.level t z := by
    have e : δ^2 ≤ g.c z*g.e z := by
      have m := h.margin z
      simp only [disc,level,mul_zero,add_zero] at m
      exact m.trans (sub_le_self _ (mul_nonneg (det z).le (sq_nonneg _)))
    have pe : 0 < g.e z := pos_of_mul_pos_right ((sq_pos_of_pos pd).trans_le e) (h.pos z).le
    apply le_trans (b := g.e z)
    · rw [div_le_iff₀ pb,mul_comm]
      exact e.trans (mul_le_mul_of_nonneg_right (h.top z) pe.le)
    · unfold level
      linarith [ht.1]
  have hi (z) : g.level t z ≤ B+2 := by unfold level; linarith [ht.2,h.energy z]
  have nn (z) : 0 ≤ g.level t z := le_trans (by positivity) (lo z)
  refine ⟨h.ca,h.cb,h.cc,h.ce,h.pos,det,?_,?_,?_⟩
  · intro z
    rw [sq]
    exact mul_le_mul ((h.top z).trans (by linarith)) (hi z) (nn z) (by positivity)
  · intro z
    exact mul_le_mul (h.determinant z).1 (lo z) (by positivity) (det z).le
  · intro z
    exact mul_le_mul (h.determinant z).2 (hi z) (nn z) pb.le

theorem RealBounds.shift (h : g.RealBounds F δ B) (pd : 0 < δ) (pb : 0 < B)
    {t r R : ℝ} (ht : 0 ≤ t) (hr : r ∈ Ioc (0:ℝ) (δ/2))
    (unit : R ≤ 1/2) (small : R ≤ δ^2 / (2*B*(1+2*B))) :
    g.ShiftMargin t R r F := by
  intro z p hp
  let v := fderiv ℝ F z (1,0)
  have pp : p^2 ≤ |p| := by nlinarith [sq_abs p,abs_nonneg p]
  have pv : p*v ≤ |p| *B := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.momentum z) (abs_nonneg p))
  have e : (p+v)^2-v^2 ≤ |p| *(1+2*B) := by linarith
  have d := pd.trans_le (h.determinant z).1
  have q : g.det z*((p+v)^2-v^2) ≤ B*(|p| *(1+2*B)) :=
    (mul_le_mul_of_nonneg_left e d.le).trans
      (mul_le_mul_of_nonneg_right (h.determinant z).2 (by positivity))
  have a := (le_div_iff₀ (by positivity : 0 < 2*B*(1+2*B))).mp (hp.trans small)
  change r^2 ≤ g.disc t z (p+v)
  have m : δ^2 ≤ g.disc 0 z v := h.margin z
  unfold disc level at m ⊢
  linarith [pow_le_pow_left₀ hr.1.le hr.2 2,mul_nonneg (h.pos z).le ht,sq_nonneg δ]

theorem real_domain (pd : 0 < δ) (pb : 0 < B) :
    ∃ m M R : ℝ, 0 < m ∧ 0 < M ∧ 0 < R ∧ R ≤ 1/2 ∧ ∀ (g : MetricData) (F : Label),
      g.RealBounds F δ B → ∀ t ∈ Icc (0:ℝ) 1, ∀ r ∈ Ioc (0:ℝ) (δ/2),
        (∃ U : Domain (g.H t) (g.V t) m (M/r^3), U.S = g.safe t r) ∧
        g.ShiftMargin t R r F := by
  let R := min (1/2) (δ^2/(2*B*(1+2*B)))
  refine ⟨δ*(δ^2/B)/(B+2)^3,B*(B+2),R,by positivity,by positivity,by unfold R; positivity,
    min_le_left _ _,?_⟩
  intro g F h t ht r hr
  exact ⟨⟨(h.bounds pd pb ht).domain hr.1 (by positivity) (by positivity),rfl⟩,
    h.shift pd pb ht.1 hr (min_le_left _ _) (min_le_right _ _)⟩

end MetricData

open PlasmaLean.Circular.Construction.Flow Persist

variable {K Y : Map3} {ω β δ B t r : ℝ}

theorem MetricData.RealBounds.of_marked (h : MarkedSeed K Y ω β)
    (top : ∀ z, (induced K Y).c z ≤ B) (energy : ∀ z, (induced K Y).e z ≤ B)
    (det : ∀ z, (induced K Y).det z ∈ Icc δ B)
    (mom : ∀ z, |fderiv ℝ h.F z (1,0)| ≤ B)
    (disc : ∀ z, δ^2 ≤ (induced K Y).disc 0 z (fderiv ℝ h.F z (1,0))) :
    (induced K Y).RealBounds h.F δ B := by
  have ay : AnalyticOnNhd ℝ Y univ := h.gradient ▸ gradient_analytic h.ak h.af h.imm
  have an := induced_analytic h.ak ay h.imm
  refine ⟨?_,?_,?_,?_,(induced_pos h.imm).1,top,energy,det,mom,disc⟩
  all_goals exact continuous_iff_continuousAt.mpr fun z =>
    (an _ (by simp) z (mem_univ _)).continuousAt

theorem marked_discriminant (h : MarkedSeed K Y ω β) (z : ℝ × ℝ) :
    (induced K Y).disc 0 z (fderiv ℝ h.F z (1,0)) =
      ((components (induced K Y) h.F z).2)^2 := by
  have energy : (induced K Y).energy z (fderiv ℝ h.F z (1,0)) (fderiv ℝ h.F z (0,1)) =
      (induced K Y).level 0 z := by
    rw [induced_energy _ (h.imm z),h.gradient]
    simp [MetricData.level,induced]
  exact ((induced K Y).branch_of_energy ((induced_pos h.imm).1 z) energy
    (AffineSurface.flow h z).1).1

theorem marked_margin (h : MarkedSeed K Y ω β) (pd : 0 < δ)
    (speed : ∀ z, ∃ a : ℝ, 0 < a ∧ a ≤ 1/δ ∧ fderiv ℝ K z (ω,1) = a • Y z)
    (z : ℝ × ℝ) : δ^2 ≤ (induced K Y).disc 0 z (fderiv ℝ h.F z (1,0)) := by
  obtain ⟨a,pa,le,e⟩ := speed z
  rw [marked_discriminant h,(induced_velocity (h.imm z) e (h.pot z) pa).2]
  exact pow_le_pow_left₀ pd.le ((le_div_iff₀ pa).mpr (by
    rw [mul_comm]; exact (le_div_iff₀ pd).mp le)) _

namespace MetricData.RealBounds

def lower (δ B : ℝ) := δ*(δ^2/B)/(B+2)^3
def upper (B r : ℝ) := B*(B+2)/r^3
def radius (δ B : ℝ) := min (1/2) (δ^2/(2*B*(1+2*B)))

def sheet (h : MarkedSeed K Y ω β) (b : (induced K Y).RealBounds h.F δ B)
    (pd : 0 < δ) (pb : 0 < B) (ht : t ∈ Icc (0:ℝ) 1) (hr : 0 < r)
    {f : ComplexMetric} (ext : f.Extends (induced K Y))
    {P Q : Angular} (lift : ComplexMetric.LiftPotential P Q h.F) :
    MetricSheet t (lower δ B) (upper B r) β where
  g := induced K Y
  f := f
  ext := ext
  F := h.F
  c := h.c
  aff := ⟨h.af,h.fx,h.fu⟩
  P := P
  Q := Q
  lift := lift
  U := (b.bounds pd pb ht).domain hr (by positivity) (by positivity)
  r := r
  pos := hr
  safe := rfl

theorem shift_small {F : Label} {g : MetricData} (h : g.RealBounds F δ B)
    (pd : 0 < δ) (pb : 0 < B) (ht : 0 ≤ t) (hr : r ∈ Ioc (0:ℝ) (δ/2))
    {R : ℝ} (le : R ≤ radius δ B) : g.ShiftMargin t R r F :=
  h.shift pd pb ht hr (le.trans (min_le_left _ _)) (le.trans (min_le_right _ _))

end MetricData.RealBounds
end PlasmaLean.Circular.CoilControl.Newton
