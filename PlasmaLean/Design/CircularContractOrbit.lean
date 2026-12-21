/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGuidingPulse
public import PlasmaLean.Design.CircularLittlejohnAlgebra
public import PlasmaLean.Design.CircularMomentumCurl
public import PlasmaLean.Theory.Kinetic.VacuumLittlejohnLocal
public import PlasmaLean.Theory.Fields.LocalFlowDisplacement

/-! # Link to the trapped-birth Littlejohn equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Kinetic.GCLittlejohn Kinetic.VacuumLittlejohnLocal Contract Fields
open scoped RealInnerProductSpace
local notation "State" => Euclid3 × ℝ
variable {p : Poly}

theorem energy_diff (hh : IsHarmonic p) {y : State}
    (hy : y.1 ∈ domain) (ne : target p y.1 ≠ 0) (w : State) :
    fderiv ℝ (hamiltonian p) y w = ⟪gradAbsB (target p) y.1,w.1⟫ + y.2*w.2 := by
  have vac : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  have b := (vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds hy)).differentiableAt two_ne_zero
  have a := (b.norm ℝ ne).hasGradientAt.hasFDerivAt
  have d : HasDerivAt (fun t : ℝ => y+t • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add y
  have z : y + (0:ℝ) • w = y := by simp
  have e := ((physical_regular hh hy ne).2.differentiableAt two_ne_zero).hasFDerivAt
  have k : HasDerivAt (fun t : ℝ => hamiltonian p (y+t • w)) (fderiv ℝ (hamiltonian p) y w) 0 :=
    (show HasFDerivAt (hamiltonian p) (fderiv ℝ (hamiltonian p) y) (y+(0:ℝ) • w)
      by rw [z]; exact e).comp_hasDerivAt (f := fun t : ℝ => y+t • w) (l := hamiltonian p) 0 d
  have n : HasDerivAt (fun t : ℝ => ‖target p (y+t • w).1‖) ⟪gradAbsB (target p) y.1,w.1⟫ 0 := by
    have f : HasFDerivAt (fun x => ‖target p x‖) (innerSL ℝ (gradAbsB (target p) y.1))
        (y+(0:ℝ) • w).1 := by rw [z]; exact a
    exact f.comp_hasDerivAt 0 d.fst
  have dv : HasDerivAt (fun t : ℝ => (y+t • w).2) w.2 0 := d.snd
  have eq := k.unique (n.add ((dv.pow 2).div_const 2))
  rw [eq]
  simp only [z]
  push_cast
  ring

theorem contract_velocity (hh : IsHarmonic p) {y : State} {ε : ℝ}
    (hy : y.1 ∈ domain) (ne : target p y.1 ≠ 0) (he : ε ≠ 0) :
    Guiding p ε y (littlejohnVelocity (target p) 1 ε⁻¹ 1 y) := by
  have vac : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  have par := vacuum_parallel vac (x := y.1) ⟨hy,ne⟩ 1 ε⁻¹ y.2
  intro w
  rw [momentum_curl hh hy ne,energy_diff hh hy ne]
  exact littlejohn_algebra (y := y) he (par.trans_ne (norm_ne_zero_iff.mpr ne)) w

/-- A reference solution stays in the regular tube throughout the interval. -/
def TubeOrbit (p : Poly) (m q r T : ℝ) (b : GCBirth) : Prop :=
  ∃ γ, GCBirthOrbitOn (target p) m q b γ T ∧
    ∀ t ∈ Icc 0 T, (γ t).1 ∈ domain ∧ target p (γ t).1 ≠ 0 ∧
      ∃ s ∈ Ioo (-π) π, dist (γ t).1 (circle s) < r

theorem Survives.orbit {r C ε : ℝ} {y : State}
    (h : Survives p r C ε y) (hh : IsHarmonic p) (he : ε ≠ 0) :
    TubeOrbit p 1 ε⁻¹ r (C/ε^2) (y.1,y.2,1) := by
  obtain ⟨γ,init,steps⟩ := h
  refine ⟨γ,⟨init,?_⟩,?_⟩
  · intro t ht
    obtain ⟨v,d,hy,ne,_,_,_,uniq⟩ := steps t ht
    rw [uniq _ (contract_velocity hh hy ne he)] at d
    exact d
  intro t ht
  obtain ⟨_,_,hy,ne,_,tube,_⟩ := steps t ht
  exact ⟨hy,ne,tube⟩

/-- Every partial solution from that birth follows the reference solution,
even when no regularity assumptions are supplied for the alternative. -/
theorem TubeOrbit.all_regular {m q r T : ℝ} {b : GCBirth}
    (h : TubeOrbit p m q r T b) (hh : IsHarmonic p) {t : ℝ} (ht : t ∈ Icc 0 T)
    {y : ℝ → State} (other : GCBirthOrbitOn (target p) m q b y t) :
    (y t).1 ∈ domain ∧ target p (y t).1 ≠ 0 ∧ 0 < BstarPar m q (target p) (y t).2 (y t).1 ∧
      ∃ s ∈ Ioo (-π) π, dist (y t).1 (circle s) < r := by
  obtain ⟨γ,hγ,reg⟩ := h
  have vac : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have val (s : ℝ) (hs : s ∈ Icc 0 T) : (γ s).1 ∈ Kinetic.VacuumLittlejohnLocal.regular (target p) domain :=
    ⟨(reg s hs).1,(reg s hs).2.1⟩
  have eq := LocalFlowDisplacement.agree_from_start other.2 (fun s hs => hγ.2 s (sub hs))
    (fun s hs => (Kinetic.VacuumLittlejohnLocal.velocity_smooth vac m q b.2.2).contDiffAt
      (((isOpen_regular vac).prod isOpen_univ).mem_nhds
        (show γ s ∈ Kinetic.VacuumLittlejohnLocal.regular (target p) domain ×ˢ univ from ⟨val s (sub hs),mem_univ _⟩)))
    (other.1.trans hγ.1.symm)
  rw [eq (right_mem_Icc.mpr ht.1),vacuum_parallel vac (val t ht)]
  exact ⟨(val t ht).1,(val t ht).2,norm_pos_iff.mpr (val t ht).2,(reg t ht).2.2⟩

/-- Nonvanishing and tube control for every partial solution. -/
theorem TubeOrbit.all {m q r T : ℝ} {b : GCBirth}
    (h : TubeOrbit p m q r T b) (hh : IsHarmonic p) {t : ℝ} (ht : t ∈ Icc 0 T)
    {y : ℝ → State} (other : GCBirthOrbitOn (target p) m q b y t) :
    target p (y t).1 ≠ 0 ∧ 0 < BstarPar m q (target p) (y t).2 (y t).1 ∧
      ∃ s ∈ Ioo (-π) π, dist (y t).1 (circle s) < r :=
  (h.all_regular hh ht other).2

end PlasmaLean.Circular.Construction.Flow.PhaseData
