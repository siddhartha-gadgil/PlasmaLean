/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMaxwellian
public import PlasmaLean.Design.CircularWholeVariation
public import PlasmaLean.Design.CircularGlobalODE
public import PlasmaLean.Design.CircularAutonomousJoint

/-! # First contact for the global Lorentz flow -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville

open Set MeasureTheory Matrix Lorentz

theorem ambient_contact {a C A D width L V : ℝ} {B n : Vec3 → Vec3}
    {r : Vec3 → ℝ} {U : Set Vec3}
    (geo : Geometry a C A D width B n r)
    (hbfield : ContDiff ℝ 1 B) {M : ℝ} (bound : ∀ x, ‖B x‖ ≤ M) (cr : Continuous r)
    (ha : a ≠ 0) (pl : 0 < L) (pw : 0 < width)
    (mu : MeasurableSet U) (fu : volume U ≠ ⊤) (vol : volume.real U ≤ V)
    (birth : ∀ x ∈ U, 0 ≤ r x)
    (collar : ∀ z : ℝ, 0 < z → 5*z ≤ width →
      ∃ S : Set Vec3, MeasurableSet S ∧ volume S ≠ ⊤ ∧ volume.real S ≤ V*z ∧
        ∀ y, r y ∈ Icc 0 (5*z) → y ∈ S)
    : ∃ φ : ℝ → Phase → Phase, (∀ x, φ 0 x = x) ∧
    (∀ x t, HasDerivAt (fun u => φ u x) (lorentz (a*L) B (φ t x)) t) ∧
    (∀ t, Function.Bijective (φ t)) ∧
    ∀ {β H : ℝ}, 0 < β → 0 ≤ H → ∀ energy : Bool,
    (ensemble (weight β energy)).real
      (position ⁻¹' U ∩ hits (fun x t => r (position (φ t x))) H) ≤
      ((C+5*C/width)+(5*A*C+D)*H/3)*(∑' i, binMass V β i*((i:ℝ)+1)^2)/L := by
  obtain ⟨φ,start,ode,bij⟩ := GlobalODE.lorentz_flow (a*L) hbfield bound
  have hf := GlobalODE.lorentz_c1 (a*L) hbfield
  have joint := JointFlow.joint hf start ode
  choose J j0 var diff using FlowVariation.launch hf joint start ode
  have cp : Continuous position := by
    unfold position
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> exact continuous_apply _
  have hc : Continuous (fun p : Phase × ℝ => r (position (φ p.2 p.1))) :=
    cr.comp (cp.comp (joint.comp (continuous_snd.prodMk continuous_fst)))
  refine ⟨φ,start,ode,bij,?_⟩
  intro β H hb ph energy
  exact maxwellian (φ := φ) (J := fun t x => J x t)
    (T := fun t x => fderiv ℝ (lorentz (a*L) B) (φ t x))
    geo ha pl hb ph pw energy mu fu vol birth collar hc start ode
    (fun x => by rw [j0]; exact LinearMap.toMatrix'_id)
    (fun _ _ => (hf.differentiable one_ne_zero _).hasFDerivAt)
    (fun x u => jac_variation (var x u)) (fun t _ => bij t) (fun t ht x => diff x t ht.1)

end PlasmaLean.Circular.Liouville
