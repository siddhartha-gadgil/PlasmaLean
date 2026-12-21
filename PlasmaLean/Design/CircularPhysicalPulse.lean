/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTimeHorizon
public import PlasmaLean.Design.CircularStateOpen
public import PlasmaLean.Design.CircularPartialArc
public import PlasmaLean.Theory.Circular.PartialDrift

/-! # Positive-volume initial states in normalized guiding-centre time -/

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

/-- Physical trajectories defined on the entire prescribed time interval. -/
def Survives (p : Poly) (r C ε : ℝ) (y : State) : Prop :=
  ∃ γ : ℝ → State, γ 0 = y ∧ ∀ t ∈ Icc 0 (C/ε^2), ∃ v,
    HasDerivAt γ v t ∧ InTube p ε (hamiltonian p y) r (γ t) v

/-- The same positive-volume open set works for every sufficiently
small nonzero scale of either sign. -/
def PhysicalPulse (p : Poly) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
    ∃ U : Set (Euclid3 × ℝ), IsOpen U ∧ 0 < volume U ∧
      ∀ ε : ℝ, ε ≠ 0 → |ε| < η → ∀ y ∈ U, Survives p r C ε y

/-- Start at a variable phase near the second mirror, then join the
partial arc to the long trajectory from the next first mirror. -/
theorem variable_phase (hh : IsHarmonic p) (hp : Seed.Fits p)
    (h : D.TimeHorizon) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 (π,(0:ℝ),2-cos θ,(0:Plane)), y.2.1 ≠ 0 →
      Survives p r C y.2.1 (D.state (y.1,y.2.2)) := by
  obtain ⟨C,hC,long⟩ := h r hr
  obtain ⟨δ,hd,data⟩ := D.tube_data hh hp hr
  have cr (n : ℕ) : ContDiffAt ℝ n (labelFlux p) 0 := (weight_axis_regular p n).neg
  have nz : labelFlux p 0 ≠ 0 := by simp [labelFlux,weight_axis hp]
  have sm := phaseSlope_smooth (fun u _ => D.density_smooth u)
    (fun u _ => D.form_smooth hh hp u) cr nz
  have part := partial_drift sm (data.and long)
  have t : Tendsto (fun y : ℝ × Chart => (y.1,y.2.2))
      (𝓝 (π,0,2-cos θ,0)) (𝓝 (π,2-cos θ,(0:Plane))) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.snd
  refine ⟨C,hC,?_⟩
  filter_upwards [part,t.eventually (D.energy_pullback π)] with y hy energy ne
  obtain ⟨hl,z,init,arc⟩ := hy
  let P := InTube p y.2.1 y.2.2.1 r
  have incl : Icc y.1 (2*π) ⊆ Icc 0 (2*π) := Icc_subset_Icc hl.1.le le_rfl
  have cw : ContinuousOn (fun u => D.clock y.2.1 (u,y.2.2.1,z u)) (Icc y.1 (2*π)) := by
    intro u hu
    have c := ((arc u hu).1.1 u (incl hu)).2.1
    exact (c.comp (x := u) (f := fun v => (v,y.2.1,y.2.2.1,z v))
      (continuousAt_id.prodMk (continuousAt_const.prodMk
        (continuousAt_const.prodMk (arc u hu).2.continuousAt)))).continuousWithinAt
  obtain ⟨T,ht,f,f0,fT,hf⟩ := D.partial_arc (P := P) hl hd cw (by
    intro u hu
    obtain ⟨low,_,dx,inT⟩ := (arc u hu).1.1 u (incl hu)
    exact ⟨low,(arc u hu).2,dx,inT ne⟩)
  obtain ⟨S,hs,b,b0,hb⟩ := (arc _ (right_mem_Icc.mpr hl.2.le)).1.2 ne
  have lb : C / y.2.1^2 ≤ S := hs
  obtain ⟨γ,start,_,traj⟩ := timed_join (P := P) ht.le
    (le_trans (by positivity) lb) (fT.trans b0.symm) hf hb
    (fun _ _ _ h k => h.2.2.2.2.2 _ k.2.2.2.2.1)
  rw [init] at f0
  refine ⟨γ,start.trans f0,?_⟩
  rw [energy]
  exact fun t ht' => traj t ⟨ht'.1,ht'.2.trans (by linarith)⟩

private theorem product_near {P : ℝ → Chart → Prop} {a : ℝ}
    (near : ∀ᶠ y in 𝓝 (π,(0:ℝ),a,(0:Plane)), P y.2.1 (y.1,y.2.2)) :
    ∃ η : ℝ, 0 < η ∧ ∃ S ∈ 𝓝 (π,a,(0:Plane)), ∀ ε : ℝ, |ε| < η → ∀ x ∈ S, P ε x := by
  have t : Tendsto (fun y : ℝ × Chart => (y.2.1,y.1,y.2.2))
      (𝓝 (0,π,a,0)) (𝓝 (π,0,a,(0:Plane))) :=
    continuousAt_snd.fst.prodMk_nhds (continuousAt_fst.prodMk_nhds continuousAt_snd.snd)
  obtain ⟨I,hi,S,hs,sub⟩ := mem_nhds_prod_iff.mp (t.eventually near)
  obtain ⟨η,he,b⟩ := Metric.mem_nhds_iff.mp hi
  exact ⟨η,he,S,hs,fun ε small x hx => sub
    (show (ε,x) ∈ I ×ˢ S from ⟨b (by simpa using small),hx⟩)⟩

/-- The full-rank state chart gives a positive-volume physical launch set. -/
theorem physical_pulse (hh : IsHarmonic p) (hp : Seed.Fits p)
    (h : D.TimeHorizon) : PhysicalPulse p := by
  intro r hr
  obtain ⟨C,hC,near⟩ := D.variable_phase hh hp h hr
  obtain ⟨η,he,S,hs,all⟩ := product_near
    (P := fun ε x => ε ≠ 0 → Survives p r C ε (D.state x)) near
  obtain ⟨U,ho,_,vol,inside⟩ := D.state_volume hh hp π hs
  refine ⟨C,η,hC,he,U,ho,vol,?_⟩
  intro ε ne small y hy
  obtain ⟨x,hx,rfl⟩ := inside hy
  exact all ε small x hx ne

end PlasmaLean.Circular.Construction.Flow.PhaseData
