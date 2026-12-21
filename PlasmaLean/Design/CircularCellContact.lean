/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAmbientContact
public import PlasmaLean.Design.CircularCompactCollar
public import PlasmaLean.Design.CircularFieldExtension
public import PlasmaLean.Design.CircularLinearTangent
/-! # Collisionless Maxwellian contact from compact cell data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville

open Set MeasureTheory Matrix Lorentz

/-- A single choice of constants works at every field scale and for both weights.
The extension is used only to continue trajectories outside the cell. -/
theorem cell_contact {a width V : ℝ} {B n : Vec3 → Vec3}
    {r : Vec3 → ℝ} {U W : Set Vec3}
    (ha : a ≠ 0) (pw : 0 < width) (cr : Continuous r)
    (hk : IsCompact {y | 0 ≤ r y}) (hw : IsOpen W) (sub : {y | 0 ≤ r y} ⊆ W)
    (hb : ContDiffOn ℝ 1 B W)
    (hn : ∀ y, r y ∈ Icc 0 width → ContDiffAt ℝ 1 n y)
    (nz : ∀ y, r y ∈ Icc 0 width → B y ⬝ᵥ B y ≠ 0)
    (grad : ∀ y, r y ∈ Icc 0 width → ∃ R : Vec3 →L[ℝ] ℝ,
      HasFDerivAt r R y ∧ ∀ w, R w = w ⬝ᵥ n y)
    (tan : ∀ y, r y = 0 → B y ⬝ᵥ n y = 0)
    (near : ∀ y, r y ∈ Icc 0 width → ∃ z, r z = 0 ∧ dist y z ≤ r y)
    (mu : MeasurableSet U) (vol : volume.real U ≤ V) (birth : ∀ x ∈ U, 0 ≤ r x)
    (strip : ∀ z : ℝ, 0 < z → 5*z ≤ width → volume.real (r ⁻¹' Icc 0 (5*z)) ≤ V*z)
    : ∃ C A D : ℝ, 0 < C ∧ 0 ≤ A ∧ 0 ≤ D ∧ ∀ L : ℝ, 0 < L →
    ∃ φ : ℝ → Phase → Phase, (∀ x, φ 0 x = x) ∧
    (∀ x t, 0 ≤ r (position (φ t x)) →
      HasDerivAt (fun u => φ u x) (lorentz (a*L) B (φ t x)) t) ∧
    (∀ t, Function.Bijective (φ t)) ∧
    ∀ {β H : ℝ}, 0 < β → 0 ≤ H → ∀ energy : Bool,
    (ensemble (weight β energy)).real
      (position ⁻¹' U ∩ hits (fun x t => r (position (φ t x))) H) ≤
      ((C+5*C/width)+(5*A*C+D)*H/3)*(∑' i, binMass V β i*((i:ℝ)+1)^2)/L := by
  obtain ⟨F,hf,⟨M,bound⟩,eq⟩ := field_extension hk hw sub hb
  have e : ∀ y, 0 ≤ r y → F y = B y := fun y h => (eq y h).self_of_nhds
  have cp (s : ℝ) : IsCompact (r ⁻¹' Icc 0 s) :=
    hk.of_isClosed_subset (isClosed_Icc.preimage cr) (fun _ h => h.1)
  have reg : ∀ y, r y ∈ Icc 0 width → ContDiffAt ℝ 1 F y := fun y _ => hf.contDiffAt
  obtain ⟨k,lin⟩ := linear_tangent (cp width) reg hn
    (fun y h => by rw [e y h.ge]; exact tan y h) near
  obtain ⟨C,A,D,geo⟩ := compact_geometry ha (cp width) reg hn
    (fun y h => by rw [e y h.1]; exact nz y h) grad lin
  refine ⟨C,A,D,geo.pos,geo.tangent,geo.nonneg,?_⟩
  intro L pl
  have fu : volume U ≠ ⊤ :=
    (measure_mono (show U ⊆ {y | 0 ≤ r y} from fun x h => birth x h)).trans_lt
      hk.measure_lt_top |>.ne
  obtain ⟨φ,start,ode,bij,contact⟩ := ambient_contact geo hf bound cr ha pl pw mu fu vol birth
    (fun z hz h => ⟨_, (cp (5*z)).measurableSet, (cp (5*z)).measure_lt_top.ne,
      strip z hz h, fun _ hy => hy⟩)
  refine ⟨φ,start,?_,bij,@contact⟩
  intro x t ht
  have same := e _ ht
  unfold position at same
  simpa only [lorentz,same] using ode x t

end PlasmaLean.Circular.Liouville
