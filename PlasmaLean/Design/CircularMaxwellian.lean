/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGaussianBox
public import PlasmaLean.Design.CircularGaussianMoment
public import PlasmaLean.Design.CircularThermalTail

/-! # First contact of a Maxwellian, including the high-speed tail -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville

open Set MeasureTheory Matrix Lorentz

def speeds (i : ℕ) := Icc ((i:ℝ)^2) (((i:ℝ)+1)^2)
def speedBin (i : ℕ) := speedSq ⁻¹' speeds i

theorem cover (x : Phase) : x ∈ ⋃ i, speedBin i := by
  let u := Real.sqrt (speedSq x)
  have p : 0 ≤ speedSq x := by
    unfold speedSq
    nlinarith [sq_nonneg (x 3),sq_nonneg (x 4),sq_nonneg (x 5)]
  have e : u^2 = speedSq x := Real.sq_sqrt p
  refine mem_iUnion.mpr ⟨⌊u⌋₊, ?_⟩
  change speedSq x ∈ speeds ⌊u⌋₊
  rw [← e]
  exact ⟨pow_le_pow_left₀ (by positivity) (Nat.floor_le (Real.sqrt_nonneg _)) 2,
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.lt_floor_add_one u).le 2⟩

theorem restrict_speed (w : ℝ → ENNReal) (i : ℕ) :
    ensemble ((speeds i).indicator w) = (ensemble w).restrict (speedBin i) := by
  have m : Measurable speedSq := by unfold speedSq; fun_prop
  have mb : MeasurableSet (speedBin i) := m measurableSet_Icc
  have h : (speeds i).indicator w ∘ speedSq = (speedBin i).indicator (w ∘ speedSq) :=
    funext fun _ => (indicator_comp_right speedSq).symm
  unfold ensemble
  rw [h,withDensity_indicator mb,restrict_withDensity mb]

def binMass (V β : ℝ) (i : ℕ) := V * ((2*((i:ℝ)+1))^3 * envelope β i)

/-- Unnormalized Maxwellian contact mass (energy = false) or mass
weighted by squared speed (energy = true). V bounds the launch volume
and five times the collar volume per unit thickness. -/
theorem maxwellian {a C A D width H L β V : ℝ} {B n : Vec3 → Vec3}
    {r : Vec3 → ℝ} {U : Set Vec3} {φ : ℝ → Phase → Phase}
    {J T : ℝ → Phase → Phase →L[ℝ] Phase}
    (geo : Geometry a C A D width B n r)
    (ha : a ≠ 0) (pl : 0 < L) (hb : 0 < β) (ph : 0 ≤ H) (pw : 0 < width)
    (energy : Bool)
    (mu : MeasurableSet U) (fu : volume U ≠ ⊤) (vol : volume.real U ≤ V)
    (birth : ∀ x ∈ U, 0 ≤ r x)
    (collar : ∀ z : ℝ, 0 < z → 5*z ≤ width →
      ∃ S : Set Vec3, MeasurableSet S ∧ volume S ≠ ⊤ ∧ volume.real S ≤ V*z ∧
        ∀ y, r y ∈ Icc 0 (5*z) → y ∈ S)
    (joint : Continuous (fun p : Phase × ℝ => r (position (φ p.2 p.1))))
    (start : ∀ x, φ 0 x = x)
    (ode : ∀ x u, HasDerivAt (fun v => φ v x) (lorentz (a*L) B (φ u x)) u)
    (init : ∀ x, jac (J 0 x) = 1)
    (lin : ∀ x u, HasFDerivAt (lorentz (a*L) B) (T u x) (φ u x))
    (var : ∀ x u i j, HasDerivAt (fun v => jac (J v x) i j)
      ((jac (T u x) * jac (J u x)) i j) u)
    (bij : ∀ t ∈ Icc 0 H, Function.Bijective (φ t))
    (diff : ∀ t ∈ Icc 0 H, ∀ x, HasFDerivAt (φ t) (J t x) x)
    :
    (ensemble (weight β energy)).real
      (position ⁻¹' U ∩ hits (fun x t => r (position (φ t x))) H) ≤
      ((C+5*C/width)+(5*A*C+D)*H/3)*(∑' i, binMass V β i*((i:ℝ)+1)^2)/L := by
  let w := weight β energy
  have mp : Measurable position := volume_split.measurable.fst
  have ms : Measurable speedSq := by unfold speedSq; fun_prop
  have mb (i) : MeasurableSet (speedBin i) := ms measurableSet_Icc
  have box (i : ℕ) := gaussian_box (w := w) i mu fu (envelope_nonneg β i)
    (fun _ hx => weight_le hb energy hx)
  have pc := geo.pos
  have pa := geo.tangent
  have pd := geo.nonneg
  refine ThermalTail.averaged (bin := speedBin) (M := binMass V β)
    pc.le (by positivity) ph pl pw (fun i => (box i).1) (fun x _ => cover x) ?_ ?_ ?_
  · intro i
    refine (box i).2.trans ?_
    unfold binMass
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right vol
      (mul_nonneg (by positivity) (envelope_nonneg β i))
  · simpa only [binMass,mul_assoc] using (summable_envelope hb).mul_left V
  intro i hi
  let s := (i:ℝ)+1
  have ps : 0 < s := by unfold s; positivity
  have thin : 5*(C*s/L) ≤ width := by rw [← mul_div_assoc, ← mul_assoc]; exact hi
  obtain ⟨S,mS,fS,vS,inc⟩ := collar (C*s/L) (by positivity) thin
  have volS := gaussian_box (w := w) i mS fS (envelope_nonneg β i)
    (fun _ hx => weight_le hb energy hx)
  let l := position ⁻¹' U ∩ speedBin i
  have ml : MeasurableSet l := (mp mu).inter (mb i)
  have sub : l ⊆ speedBin i := inter_subset_right
  have fin : ensemble ((speeds i).indicator w) l ≠ ⊤ := by
    rw [restrict_speed,Measure.restrict_apply ml,inter_eq_left.mpr sub]
    exact (box i).1
  have contact := phase_contact (M := binMass V β i) geo ha pl ps ph thin
    ((measurable_weight β energy).indicator (show MeasurableSet (speeds i) from measurableSet_Icc))
    ml fin joint start ode init lin var bij diff
    (fun x hx => show 0 ≤ r (position x) ∧ velocity x ⬝ᵥ velocity x ≤ s^2 from by
      refine ⟨birth _ hx.1,?_⟩
      simpa [velocity,dotProduct,Fin.sum_univ_three,speedSq,add_assoc] using
        (show speedSq x ≤ s^2 from hx.2.2))
    (position ⁻¹' S) (mp mS)
    (by rw [restrict_speed, Measure.restrict_apply (mp mS)]; exact volS.1)
    (fun y hy _ => inc _ hy)
    (by
      rw [restrict_speed,Measure.real,Measure.restrict_apply (mp mS)]
      refine volS.2.trans ?_
      have e := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right vS (show 0 ≤ (2*s)^3 by positivity)) (envelope_nonneg β i)
      unfold binMass
      unfold s at *
      exact e.trans (le_of_eq (by ring)))
  rw [restrict_speed,Measure.restrict_restrict ml,inter_eq_left.mpr sub,
    Measure.real,Measure.restrict_apply (ml.inter (closed_hits (d := fun x t =>
      r (position (φ t x))) (H := H) joint).measurableSet),
    inter_eq_left.mpr inter_subset_left] at contact
  exact contact

end PlasmaLean.Circular.Liouville
