/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularJet
public import PlasmaLean.Design.CircularDirect
public import PlasmaLean.Design.CircularOffset
public import PlasmaLean.Design.CircularAssembled

/-! # The quadratic change of the actual action under all three controls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {θ : ℝ}

namespace Flow

/-- At the first differing order, the assembled perturbation is transverse
and the physical force is the normalized cubic gradient divided by √b. -/
theorem assembled_direct (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (a : Program) (k : ℝ) (b : Program) (s x y : ℝ) :
    let u := Control.launch s x y
    Direct g (assemble p a k b) u.1 u.2 2 (source a s x y) := by
  let u := Control.launch s x y
  let V := fun t => offset (displacement u.1 u.2 t) t
  let q := total a k b
  let B := second q V
  have cv : Continuous V := offset_cont hh hp u.1 u.2
  have cb : Continuous B := second_cont q cv
  have force_eq (t : ℝ) : angular t (B t) = 0 ∧
      (Axis.radial t (B t)/(2-cos t),B t 2/(2-cos t)) = source a s x y t := by
    have h := transverse_quadratic (total_harmonic a k b) (fun t => (total_zero a k b t).2)
      t (displacement u.1 u.2 t).1 (displacement u.1 u.2 t).2 (a.amp false t) (a.amp true t)
      (total_radial a k b t).1 (total_radial a k b t).2
    have h' : (Axis.radial t (B t), B t 2) =
        force (a.amp false t) (a.amp true t) (displacement u.1 u.2 t).1
          (displacement u.1 u.2 t).2 := h.2
    refine ⟨h.1,?_⟩
    rw [(Prod.mk.inj h').1,(Prod.mk.inj h').2]
    exact source_formula a s x y t
  have cc : Continuous circle := by unfold circle; fun_prop
  have li := FlowVariation.quadratic_limit (X := fun e t => offset (g.ray u.1 u.2 e t) t)
    (PolynomialField.smooth q) cc (isCompact_Icc (a := -π) (b := π))
    (fun t _ => (total_zero a k b t).1) (fun t _ => (total_zero a k b t).2)
    cv.continuousOn (g.offset_limit u.1 u.2)
  have hf := field_and_seed hh hp a k b
  have src : source a s x y = fun t =>
      (Axis.radial t (B t)/(2-cos t),B t 2/(2-cos t)) := funext fun t => (force_eq t).2.symm
  rw [src]
  apply direct_of_field g hh hp hf.1 hf.2.1 u.1 u.2 (by norm_num : 0 < (2:ℕ))
    cb.continuousOn (fun t => (force_eq t).1)
  intro δ hd
  filter_upwards [li δ hd] with e he t ht
  rw [assemble_eq,field_sum]
  simp only [position_offset]
  exact he t ht

/-- For every harmonic seed and every program the difference of the two
actual actions divided by the squared launch parameter tends to the
prescribed quadratic correction. Both actions use angle-zero launches. -/
theorem quadratic_change (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (ht : θ ∈ Ioo 0 π) (hz : response 3 (5/2) omega 2 θ 1 0 = 0)
    (a : Program) (k : ℝ) (b : Program) (f : Flow (assemble p a k b) π) (s x y : ℝ) :
    let u := Control.launch s x y
    Tendsto (fun e => (f.action θ u.1 u.2 e - g.action θ u.1 u.2 e) / e^2) (𝓝[≠] 0)
      (𝓝 (form (quadratic θ s a) x y)) := by
  have hf := field_and_seed hh hp a k b
  exact g.quadratic_of_direct f hh hp hf.1 hf.2.1 ht hz s x y a
    (g.assembled_direct hh hp a k b s x y)

end Flow

/-- One pair of angles works for every seed and every desired quadratic
change. The two scalar integral controls remain available. -/
theorem prescribe_change :
    ∃ θ ∈ Ioo 0 π, ∃ s ∈ Ioo (-θ) θ,
      Function.Bijective (fun z : Plane => Control.launch s z.1 z.2) ∧
      ∀ (p : Poly), IsHarmonic p → Seed.Fits p →
      ∀ (D : Quad) (mag : Program → ℝ) (bounce : Program → ℝ → ℝ),
      ∃ (a : Program) (k : ℝ) (b : Program),
      let q := assemble p a k b
      IsHarmonic q ∧ Seed.Fits q ∧ VacuumField domain (target q) ∧
      (k = 0 ∨ k = 1) ∧ mag a + k * magneticSlope (5/2) omega ≠ 0 ∧
      bounce a k + quartic θ s b = 1 ∧
      ∃ (g : Flow p π) (f : Flow q π), ∀ x y : ℝ,
        let u := Control.launch s x y
        HasDerivAt (g.action θ u.1 u.2) 0 0 ∧ HasDerivAt (f.action θ u.1 u.2) 0 0 ∧
        Tendsto (fun e => (f.action θ u.1 u.2 e - g.action θ u.1 u.2 e) / e^2) (𝓝[≠] 0)
          (𝓝 (form D x y)) := by
  obtain ⟨θ,ht,s,hs,hz,_,sel⟩ := select_programs
  refine ⟨θ,ht,s,hs,launch_bijective s,?_⟩
  intro p hh hp D mag bounce
  obtain ⟨a,k,b,eq,hk,hmag,hb⟩ := sel (((-1,0,-1) : Quad)-D) mag bounce
  have e : quadratic θ s a = D :=
    add_left_cancel (eq.trans (sub_add_cancel ((-1,0,-1) : Quad) D).symm)
  obtain ⟨ih,iq,hv⟩ := field_and_seed hh hp a k b
  obtain ⟨g⟩ := flow_exists hh hp pi_pos.le
  obtain ⟨f⟩ := flow_exists ih iq pi_pos.le
  refine ⟨a,k,b,ih,iq,hv,hk,hmag,hb,g,f,?_⟩
  intro x y
  let u := Control.launch s x y
  have hz' := all_directions ht hz u.1 u.2
  refine ⟨?_,?_,?_⟩
  · simpa only [hz'] using g.action_deriv hh hp ht u.1 u.2
  · simpa only [hz'] using f.action_deriv ih iq ht u.1 u.2
  · rw [← e]
    exact g.quadratic_change hh hp ht hz a k b f s x y

end PlasmaLean.Circular.Construction
