/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGuidingEquation
public import PlasmaLean.Design.CircularGuidingUnique
public import PlasmaLean.Design.CircularTimedArc
public import PlasmaLean.Theory.Circular.TimedChain

/-! # Confinement in normalized guiding-centre time -/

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

/-- A physical state with its unique guiding-centre velocity inside the
specified open tube, on the prescribed energy surface. -/
def InTube (p : Poly) (ε b r : ℝ) (y v : State) : Prop :=
  y.1 ∈ domain ∧ target p y.1 ≠ 0 ∧ hamiltonian p y = b ∧
  (∃ t ∈ Ioo (-π) π, dist y.1 (circle t) < r) ∧
  Guiding p ε y v ∧ ∀ w, Guiding p ε y w → v = w

/-- Conditions along every point of a cycle, uniform in scale and launch. -/
theorem tube_data (hh : IsHarmonic p) (hp : Seed.Fits p) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 ((0:ℝ),2-cos θ,(0:Plane)), ∀ u ∈ Icc 0 (2*π),
      let x := (u,q.2)
      δ ≤ D.clock q.1 x ∧
      ContinuousAt (fun y : ℝ × Chart => D.clock y.2.1 (y.1,y.2.2)) (u,q) ∧
      DifferentiableAt ℝ D.state x ∧
      (q.1 ≠ 0 → InTube p q.1 q.2.1 r (D.state x)
        ((D.clock q.1 x)⁻¹ • fderiv ℝ D.state x (D.direction q.1 x))) := by
  obtain ⟨δ,pos,clock⟩ := D.clock_bound hh hp
  let z : Chart := (0,2-cos θ,0)
  let good := fun y : ℝ × Chart =>
    let x := (y.1,y.2.2)
    DifferentiableAt ℝ D.state x ∧
    (y.2.1 ≠ 0 → D.Shell y.2.1 x → 0 < D.clock y.2.1 x →
      InTube p y.2.1 y.2.2.1 r (D.state x)
        ((D.clock y.2.1 x)⁻¹ • fderiv ℝ D.state x (D.direction y.2.1 x)))
  have h : ∀ᶠ q in 𝓝 z, ∀ u ∈ Icc 0 (2*π), good (u,q) := by
    apply moving_interval (z := z) (l := fun _ => 0) (r := fun _ => 2*π) (P := good)
      (by positivity) continuousAt_const continuousAt_const
    intro u _
    let a := (u,2-cos θ,(0:Plane))
    have t : Tendsto (fun y : ℝ × Chart => (y.1,y.2.2)) (𝓝 (u,z)) (𝓝 a) :=
      continuousAt_fst.prodMk_nhds continuousAt_snd.snd
    have c := D.state_smooth hh hp u 1
    have b : ∀ᶠ x in 𝓝 a, dist (D.state x).1 (circle (D.angle a)) < r :=
      (c.continuousAt.fst.dist continuousAt_const).eventually
        (gt_mem_nhds (by change dist (D.spatial a) _ < r; rw [D.spatial_zero,dist_self]; exact hr))
    filter_upwards [t.eventually (c.eventually (by simp)),t.eventually b,
      t.eventually (D.state_valid hh hp u),t.eventually (D.energy_pullback u),
      t.eventually (D.guiding_equation hh hp u),D.guiding_regular hh hp u]
      with y dy close valid energy eq unique
    refine ⟨dy.differentiableAt (by simp),?_⟩
    intro ne sh pc
    have ge := eq y.2.1 sh pc
    exact ⟨valid.1,valid.2,energy,⟨D.angle a,D.angle_inside u,close⟩,ge,
      fun w => unique _ w ne ge⟩
  refine ⟨δ,pos,?_⟩
  filter_upwards [clock,h,D.regular hh hp] with q cl near sh u hu
  obtain ⟨low,cont⟩ := cl u hu
  exact ⟨low.le,cont,(near u hu).1,fun ne => (near u hu).2 ne (sh u hu) (pos.trans low)⟩

/-- A uniform inverse-square lower bound in physical model time. -/
def TimeHorizon : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ q in 𝓝 ((0:ℝ),2-cos θ,(0:Plane)), q.1 ≠ 0 →
      ∃ T ≥ C / q.1^2, ∃ γ : ℝ → State, γ 0 = D.state (0,q.2) ∧
        ∀ t ∈ Icc 0 T, ∃ v, HasDerivAt γ v t ∧ InTube p q.1 q.2.1 r (γ t) v

theorem time_horizon (hh : IsHarmonic p) (hp : Seed.Fits p)
    {f : Chart → ℝ → Plane} (hc : D.Confined f) : D.TimeHorizon := by
  intro r hr
  obtain ⟨δ,hd,data⟩ := D.tube_data hh hp hr
  obtain ⟨T,ht,steps⟩ := hc.2.2.2.1 _ data
  refine ⟨T*(2*π*δ),by positivity,?_⟩
  filter_upwards [steps] with q step ne
  let N := ⌊T / q.1^2⌋₊ + 1
  let a := fun i => D.state (0,(cycleStart f q i).2)
  let P := InTube p q.1 q.2.1 r
  have positive : 0 < q.1^2 := sq_pos_of_ne_zero ne
  have slices : ∀ i < N, ∃ S ≥ 2*π*δ, ∃ γ : ℝ → State, γ 0 = a i ∧ γ S = a (i+1) ∧
      ∀ t ∈ Icc 0 S, ∃ v, HasDerivAt γ v t ∧ P (γ t) v := by
    intro i hi
    have budget : (i:ℝ) * q.1^2 ≤ T := by
      rw [← le_div_iff₀ positive]
      exact (Nat.cast_le.mpr (Nat.le_of_lt_succ hi)).trans (Nat.floor_le (by positivity))
    obtain ⟨init,h⟩ := step i budget
    let z := f (cycleStart f q i)
    have cw : ContinuousOn (fun u => D.clock q.1 (u,q.2.1,z u)) (Icc 0 (2*π)) := by
      intro u hu
      have c := ((h u hu).1 u hu).2.1
      exact (c.comp (x := u) (f := fun v => (v,q.1,q.2.1,z v))
        (continuousAt_id.prodMk (continuousAt_const.prodMk
          (continuousAt_const.prodMk (h u hu).2.continuousAt)))).continuousWithinAt
    obtain ⟨S,hs,γ,start,stop,traj⟩ := D.timed_arc (P := P) hd cw (by
      intro u hu
      obtain ⟨low,_,dx,inT⟩ := (h u hu).1 u hu
      exact ⟨low,(h u hu).2,dx,inT ne⟩)
    refine ⟨S,hs,γ,?_,?_,traj⟩
    · unfold z at start
      rw [init] at start
      exact start
    · simpa only [z,a,cycleStart,Function.iterate_succ_apply'] using stop
  obtain ⟨S,hs,γ,init,_,traj⟩ := timed_chain (N := N) (by positivity) (Nat.succ_pos _) slices
    (fun _ _ _ h k => h.2.2.2.2.2 _ k.2.2.2.2.1)
  refine ⟨S,?_,γ,init,traj⟩
  have hn : T / q.1^2 < N := by
    simp only [N,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  rw [mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_right hn.le (by positivity)).trans hs

end PlasmaLean.Circular.Construction.Flow.PhaseData
