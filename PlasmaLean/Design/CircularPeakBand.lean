/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularEnergyAction
public import PlasmaLean.Design.CircularStableQuadratic
public import PlasmaLean.Theory.Circular.QuadraticHessian
public import PlasmaLean.Theory.Circular.PrimitiveTangent

/-! # An open energy band of nondegenerate action maxima for the stable vacuum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


variable {p : Poly} {θ s : ℝ} (g : Flow p π)

/-- One common disk and energy interval. The critical label can move
with energy but stays in the inner half of the disk. -/
def PeakBand (a : ℝ) : Prop :=
  ∃ (c : ℝ → Plane) (m δ R : ℝ), PeakFamily g.energyAction a c m ∧ 0 < δ ∧ 0 < R ∧
    ∀ b ∈ Ioo (a-δ) (a+δ), ‖c b‖ < R/2 ∧
      fderiv ℝ (fun z => g.energyAction (b,z)) (c b) = 0 ∧
      ∀ z : Plane, ‖z‖ < R →
        m*‖z-c b‖^2 ≤ g.energyAction (b,c b)-g.energyAction (b,z) ∧
        ∀ v : Plane, fderiv ℝ (fderiv ℝ (fun x => g.energyAction (b,x))) z v v ≤
          -m*‖v‖^2

theorem peak_band (hh : IsHarmonic p) (hp : Seed.Fits p) (ht : θ ∈ Ioo 0 π)
    (lim : ∀ x y : ℝ, let u := Control.launch s x y
      Tendsto (fun e : ℝ => (g.labelAction θ (e • u) - g.labelAction θ 0)/e^2)
        (𝓝[≠] 0) (𝓝 (-(x^2+y^2)))) : g.PeakBand (2-cos θ) := by
  let a := 2-cos θ
  let J := g.labelAction θ
  have smooth : ContDiffAt ℝ 2 J 0 := by simpa [J] using g.labelAction_smooth hh hp ht 2
  have hz : fderiv ℝ J 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    obtain ⟨⟨x,y⟩,he⟩ := (Control.launch_bijective s).surjective u
    subst u
    exact (quadratic_hessian smooth (lim x y)).1
  have neg (u : Plane) (hu : u ≠ 0) : fderiv ℝ (fderiv ℝ J) 0 u u < 0 := by
    obtain ⟨⟨x,y⟩,he⟩ := (Control.launch_bijective s).surjective u
    subst u
    change Control.launch s x y ≠ 0 at hu
    change fderiv ℝ (fderiv ℝ J) 0 (Control.launch s x y) (Control.launch s x y) < 0
    rw [(quadratic_hessian smooth (lim x y)).2]
    by_cases h : x = 0
    · have hn : y ≠ 0 := by intro hy; simp [h,hy,Control.launch] at hu
      linarith [sq_pos_of_ne_zero hn,sq_nonneg x]
    linarith [sq_pos_of_ne_zero h,sq_nonneg y]
  have cf := g.energyAction_smooth hh hp ht
  obtain ⟨c,m,peak⟩ := peak_family cf hz neg
  obtain ⟨M,pm,top⟩ := uniform_concavity cf neg
  let d := min m M
  have pd : 0 < d := lt_min peak.positive pm
  have q : PeakFamily g.energyAction a c d := by
    refine ⟨peak.center,peak.regular,pd,peak.critical,?_⟩
    filter_upwards [peak.barrier] with x hx
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hx
  obtain ⟨R,hr,sub⟩ := Metric.mem_nhds_iff.mp (q.barrier.and top)
  have small : ∀ᶠ b in 𝓝 a, ‖c b‖ < R/2 :=
    (q.regular 0).continuousAt.norm.eventually (gt_mem_nhds (by
      change ‖c a‖ < R/2; rw [q.center,norm_zero]; exact half_pos hr))
  obtain ⟨δ,hδ,u⟩ := Metric.mem_nhds_iff.mp
    (small.and (q.critical.and (eventually_mem_set.mpr (Metric.ball_mem_nhds a hr))))
  refine ⟨c,d,δ,R,q,hδ,hr,?_⟩
  intro b hb
  obtain ⟨cent,crit,dist⟩ := u (show b ∈ Metric.ball a δ from by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hb.1,hb.2])
  refine ⟨cent,crit,?_⟩
  intro z hz'
  have e : (b,z) ∈ Metric.ball (a,(0:Plane)) R := by
    rw [Metric.mem_ball,Prod.dist_eq,dist_zero_right]
    exact max_lt dist hz'
  obtain ⟨loss,cap⟩ := sub e
  exact ⟨loss,fun v => (cap v).trans (mul_le_mul_of_nonneg_right
    (neg_le_neg (min_le_right _ _)) (sq_nonneg _))⟩

theorem PeakBand.horizon {g : Flow p π} {a κ : ℝ} {F : ℝ × ℝ × Plane → Plane}
    {S : ℝ × ℝ × Plane → ℝ} {L : Plane → Plane →L[ℝ] ℝ}
    (h : g.PeakBand a) (cj : ContDiffAt ℝ 2 g.energyAction (a,0))
    (prim : ReturnPrimitive g.energyAction a κ F S L) : ReturnHorizon F a := by
  obtain ⟨c,m,_,_,peak,_⟩ := h
  exact peak.horizon cj (prim.tangent cj)

end PlasmaLean.Circular.Construction.Flow
