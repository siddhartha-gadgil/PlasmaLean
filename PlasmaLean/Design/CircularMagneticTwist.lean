/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularRadialDrift
public import PlasmaLean.Design.CircularChart
public import PlasmaLean.Theory.Circular.NoAttractor

/-! # Vanishing of the radial term and magnetic twist in one chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {g : Flow p (2*π)} {Q H : Plane → Plane} {A B τ ρ : ℝ}

/-- The local return preserves a positive section density. A continuous
function with an isolated strict minimum cannot move strictly in either
direction throughout a punctured neighbourhood. -/
theorem no_drift (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (E : Plane → ℝ) (ce : Continuous E) (e0 : E 0 = 0)
    (pos : ∀ᶠ z in 𝓝[≠] 0, 0 < E z) :
    ¬ (∀ᶠ z in 𝓝[≠] 0, E (g.returnMap z) < E z) ∧
    ¬ (∀ᶠ z in 𝓝[≠] 0, E z < E (g.returnMap z)) := by
  obtain ⟨s,hs,inj⟩ := g.return_inj hh hp
  have hu : {z : Plane | 0 < 1+z.1} ∈ 𝓝 0 :=
    (isOpen_lt continuous_const (continuous_const.add continuous_fst)).mem_nhds (by simp)
  have onto : 𝓝 (0:Plane) ≤ Filter.map g.returnMap (𝓝 0) := by
    intro t ht
    exact mem_of_superset (g.return_open hh hp _ (Filter.mem_map.mp ht)) (image_preimage_subset _ _)
  have r0 : g.returnMap 0 = 0 := g.zero _ ⟨neg_le_self (by positivity),le_rfl⟩
  exact FlowVariation.no_attractor r0 (inter_mem hs hu) (inj.mono inter_subset_left) onto
    ((weight_cont hh).mono inter_subset_right) (by rw [weight_axis hp]; norm_num)
    (g.weighted_det hh hp) ce e0 pos

theorem UniformTurn.radial_zero (h : g.UniformTurn Q H A B τ ρ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hq : QuadraticMap Q) (ch : CubicMap H)
    (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) : ρ = 0 := by
  obtain ⟨hz,s,hs,inj⟩ := chart_local hq ch
  have e0 : chartEnergy Q H A B 0 = 0 := by simp [chartEnergy,hz,energy,ellipseDot]
  obtain ⟨dec,inc⟩ := g.no_drift hh hp _ (chartEnergy_cont hq ch A B) e0
    (chartEnergy_pos hA hB hz hs inj)
  by_contra hn
  have drift := h.drift hA hB ha hb hn
  rcases lt_or_gt_of_ne hn with neg|pos
  · apply dec
    filter_upwards [drift] with z he
    exact sub_neg.mp (neg_of_mul_pos_right he neg.le)
  · apply inc
    filter_upwards [drift] with z he
    exact sub_pos.mp (pos_of_mul_pos_right he pos.le)

/-- The cubic normal form has zero radial coefficient, with a uniform
phase expansion and a uniform little-o energy defect. -/
def MagneticTwist (g : Flow p (2*π)) (A B τ : ℝ) : Prop :=
  ∃ Q H D, g.Normalizes Q H D ∧ CubicMap H ∧ CubicMap D ∧
    (∀ z, D (monodromy z) = monodromy (D z)) ∧ g.UniformTurn Q H A B τ 0 ∧
    (∀ α : ℝ, let z := ellipse A B α
      ellipseDot A B (monodromy z) (D z) = 0 ∧ pairing z.1 z.2 (D z) = 2*τ) ∧
    ∃ e : OpenPartialHomeomorph Plane Plane, (e : Plane → Plane) = chart Q H ∧
      (0:Plane) ∈ e.source ∧ (0:Plane) ∈ e.target

theorem ConstantPhase.twist (h : g.ConstantPhase A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B)
    (hd : A^2-B^2=4*(5/2)/omega) : g.MagneticTwist A B τ := by
  obtain ⟨Q,H,D,ρ,n,ch,cd,comm,uniform,val⟩ := h.uniform hh hp ha hb hd
  have zero := uniform.radial_zero hh hp n.1 ch hA hB ha hb
  subst ρ
  exact ⟨Q,H,D,n,ch,cd,comm,uniform,val,chart_homeomorph n.1 ch⟩

end PlasmaLean.Circular.Construction.Flow

namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter Control
open scoped Topology

/-- One harmonic vacuum field realizes the uniform magnetic twist and the
strict local maximum with two mirrors. The scalar quartic bounce integral
can be prescribed after the magnetic amplitude has been selected. -/
theorem magnetic_twist_construction :
    ∃ θ ∈ Ioo 0 π, ∃ s ∈ Ioo (-θ) θ, ∃ A B τ : ℝ,
    0 < A ∧ 0 < B ∧ (5/2+3)*B/omega=A ∧ (3-5/2)*A/omega=B ∧
    A^2-B^2=4*(5/2)/omega ∧ 300*π/11 ≤ |τ| ∧
    ∃ (p : Poly) (k : ℝ), (k = 0 ∨ k = 1) ∧ ∀ y : ℝ, ∃ b : Program,
      quartic θ s b = y ∧
      let q := p + Control.tail k b
      IsHarmonic q ∧ Seed.Fits q ∧ VacuumField domain (target q) ∧
      (∃ f : Flow q π, (∀ᶠ z in 𝓝[≠] (0:Plane), f.labelAction θ z < f.labelAction θ 0) ∧
        ∀ᶠ z in 𝓝 (0:Plane), ∃ l r, f.Mirrors θ z.1 z.2 1 l r) ∧
      Nonempty (Flow q (2*π)) ∧ ∀ F : Flow q (2*π), F.MagneticTwist A B τ := by
  obtain ⟨θ,ht,s,hs,A,B,τ,hA,hB,ha,hb,hd,hm,p,k,hk,sel⟩ := constant_phase_construction
  refine ⟨θ,ht,s,hs,A,B,τ,hA,hB,ha,hb,hd,hm,p,k,hk,?_⟩
  intro y
  obtain ⟨b,hy,ih,iq,hv,peak,F,all⟩ := sel y
  exact ⟨b,hy,ih,iq,hv,peak,F,fun g => (all g).twist ih iq hA hB ha hb hd⟩

end PlasmaLean.Circular.Construction
