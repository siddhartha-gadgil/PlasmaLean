/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularExtendedEquation
public import PlasmaLean.Design.CircularChartRank
public import PlasmaLean.Theory.Circular.SkewPullback

/-! # Guiding-centre Hamiltonian and pullback in Cartesian coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {g : Flow p π} {θ : ℝ} (D : PhaseData g θ)

open scoped RealInnerProductSpace
local notation "State" => Euclid3 × ℝ
local notation "Chart" => ℝ × ℝ × Plane

/-- Unit mass and magnetic moment, with parallel velocity in the last slot. -/
def hamiltonian (p : Poly) (y : State) := ‖target p y.1‖ + y.2^2 / 2

/-- The parallel part of the guiding-centre one-form. -/
def momentum (p : Poly) (y : State) : State →L[ℝ] ℝ :=
  (y.2 / ‖target p y.1‖) • ((innerSL ℝ (target p y.1)).comp
    (ContinuousLinearMap.fst ℝ Euclid3 ℝ))

theorem momentum_apply (y w : State) :
    momentum p y w = y.2 * (⟪target p y.1,w.1⟫ / ‖target p y.1‖) := by
  change y.2 / ‖target p y.1‖ * ⟪target p y.1,w.1⟫ = _
  ring

/-- Normalized guiding-centre equation in physical coordinates tested
against arbitrary displacements of position and parallel velocity. -/
def Guiding (p : Poly) (ε : ℝ) (y v : State) : Prop :=
  ∀ w : State, triple (target p y.1) v.1 w.1 +
    ε * (fderiv ℝ (momentum p) y v w - fderiv ℝ (momentum p) y w v) =
      -ε * fderiv ℝ (hamiltonian p) y w

theorem physical_regular (hh : IsHarmonic p) {y : State}
    (hy : y.1 ∈ domain) (ne : target p y.1 ≠ 0) :
    ContDiffAt ℝ 2 (momentum p) y ∧ ContDiffAt ℝ 2 (hamiltonian p) y := by
  have vac : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  have b := (vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds hy)).comp
    y (f := Prod.fst) contDiffAt_fst
  have c := b.norm ℝ ne
  refine ⟨(contDiffAt_snd.div c (norm_ne_zero_iff.mpr ne)).smul
    ((((innerSL ℝ : Euclid3 →L[ℝ] Euclid3 →L[ℝ] ℝ).contDiff.contDiffAt).comp
      y b).clm_comp contDiffAt_const),?_⟩
  exact c.add (by fun_prop : ContDiffAt ℝ 2 (fun w : State => w.2^2 / 2) y)

/-- The base spatial trajectory stays on the unit circle. -/
theorem spatial_zero (u : ℝ) :
    D.spatial (u,2-cos θ,0) = circle (D.angle (u,2-cos θ,0)) := by
  simp [spatial,linePosition,position,g.zero _ (Ioo_subset_Icc_self (D.angle_inside u))]

theorem state_valid (hh : IsHarmonic p) (hp : Seed.Fits p) (u : ℝ) :
    ∀ᶠ x in 𝓝 (u,2-cos θ,(0:Plane)),
      (D.state x).1 ∈ domain ∧ target p (D.state x).1 ≠ 0 := by
  let x : Chart := (u,2-cos θ,0)
  have t := (D.state_smooth hh hp u 1).continuousAt.fst
  have b : (D.state x).1 ∈ domain := by
    change D.spatial _ ∈ domain
    rw [D.spatial_zero]
    simpa [position] using position_mem (D.angle x) 0 0 (by norm_num)
  have vac : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  have ne : target p (D.state x).1 ≠ 0 := by
    intro e
    have a := (g.solution.self_of_nhds.2 _ (Ioo_subset_Icc_self (D.angle_inside u))).2.2
    change 1/2 < angular (D.angle x) (target p (D.state x).1) at a
    norm_num [e,angular] at a
  exact (t.eventually (vac.isOpen.mem_nhds b)).and
    (((vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds b)).continuousAt.comp
      (x := x) (f := D.spatial) t).eventually_ne ne)

theorem dstate (hh : IsHarmonic p) (hp : Seed.Fits p) (u : ℝ) :
    ∀ᶠ x in 𝓝 (u,2-cos θ,(0:Plane)), ∀ v : Chart,
      (fderiv ℝ D.state x v).1 = fderiv ℝ D.spatial x v := by
  filter_upwards [(D.state_smooth hh hp u 1).eventually (by simp)] with x dx v
  exact (congrArg (fun L : Chart →L[ℝ] Euclid3 => L v)
    ((dx.differentiableAt (by simp)).hasFDerivAt.fst.fderiv)).symm

theorem momentum_pullback (hh : IsHarmonic p) (hp : Seed.Fits p) (u : ℝ) :
    ∀ᶠ x in 𝓝 (u,2-cos θ,(0:Plane)), ∀ v : Chart,
      D.parallel x v = momentum p (D.state x) (fderiv ℝ D.state x v) := by
  have t : Tendsto Prod.snd (𝓝 (u,2-cos θ,(0:Plane))) (𝓝 (2-cos θ,(0:Plane))) :=
    continuousAt_snd
  have s : Tendsto Prod.fst (𝓝 (u,2-cos θ,(0:Plane))) (𝓝 u) := continuousAt_fst
  filter_upwards [D.dstate hh hp u,
    t.eventually (D.parallel_pullback_interval hh hp (show u-1 < u+1 by linarith)),
    s.eventually (Icc_mem_nhds (by linarith : u-1 < u) (by linarith : u < u+1))]
    with x dx eq b v
  rw [momentum_apply,dx]
  exact (eq x.1 b v).symm

/-- The chart energy is the physical Hamiltonian. -/
theorem energy_pullback (u : ℝ) :
    ∀ᶠ x in 𝓝 (u,2-cos θ,(0:Plane)), hamiltonian p (D.state x) = x.2.1 := by
  have t : Tendsto Prod.snd (𝓝 (u,2-cos θ,(0:Plane))) (𝓝 (2-cos θ,(0:Plane))) :=
    continuousAt_snd
  filter_upwards [t.eventually D.near] with x hx
  obtain ⟨_,ll,rr,_,eq,dg,pg,_,pw,_⟩ := hx
  have orb := phase_orbit (f := fun t => g.energyGap (t,x.2)) (ll.trans rr) eq dg pg pw x.1
  have e : D.velocity x ^ 2 / 2 = g.energyGap (D.angle x,x.2) := orb.2.1
  change ‖target p (D.spatial x)‖ + D.velocity x ^ 2 / 2 = _
  rw [e]
  simp [energyGap,strength,ray,field,spatial,linePosition]

end PlasmaLean.Circular.Construction.Flow.PhaseData
