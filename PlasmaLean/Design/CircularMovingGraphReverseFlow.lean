/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAmbientContact

/-! # Global reversible Lorentz flow for radial velocity weights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville

open Set MeasureTheory Matrix Lorentz

/-- A complete flow preserving every ensemble with a measurable density
depending only on squared speed, including at negative times. -/
structure ReversibleFlow (k : ℝ) (B : Vec3 → Vec3) (φ : ℝ → Phase → Phase) : Prop where
  start : ∀ x, φ 0 x = x
  ode : ∀ x t, HasDerivAt (fun u => φ u x) (lorentz k B (φ t x)) t
  joint : Continuous (Function.uncurry φ)
  inverse : ∀ t x, φ (-t) (φ t x) = x
  speed : ∀ t x, speedSq (φ t x) = speedSq x
  preserves : ∀ t {w : ℝ → ENNReal}, Measurable w →
    MeasurePreserving (φ t) (ensemble w) (ensemble w)

variable {B : Vec3 → Vec3} {φ : ℝ → Phase → Phase} {k : ℝ}

theorem ReversibleFlow.bijective (f : ReversibleFlow k B φ) (t : ℝ) :
    Function.Bijective (φ t) :=
  ⟨Function.LeftInverse.injective (f.inverse t),
    Function.RightInverse.surjective (fun x => by simpa using f.inverse (-t) x :
      Function.RightInverse (φ (-t)) (φ t))⟩

/-- Positive-time preservation follows from the variational equation.
For negative time use the continuous inverse, avoiding a second variational proof. -/
theorem reversible_flow (k : ℝ) (hb : ContDiff ℝ 1 B) {M : ℝ} (bound : ∀ x, ‖B x‖ ≤ M) :
    ∃ φ : ℝ → Phase → Phase, ReversibleFlow k B φ := by
  obtain ⟨φ,start,ode,bij⟩ := GlobalODE.lorentz_flow k hb bound
  have hf := GlobalODE.lorentz_c1 k hb
  have joint := JointFlow.joint hf start ode
  have inv (t : ℝ) (x : Phase) : φ (-t) (φ t x) = x := by
    have d (s : ℝ) : HasDerivAt (fun u => φ (u+t) x) (lorentz k B (φ (s+t) x)) s := by
      simpa [Function.comp_def] using (ode x (s+t)).scomp s ((hasDerivAt_id' s).add_const t)
    have e := GlobalODE.unique hf (ode (φ t x)) d (by simp [start])
    simpa [start] using congrFun e (-t)
  have sp (t : ℝ) (x : Phase) : speedSq (φ t x) = speedSq x := by
    simpa [start] using speed (x := fun r => φ r x) (ode x) t
  refine ⟨φ,start,ode,joint,inv,sp,?_⟩
  choose J j0 var diff using FlowVariation.launch hf joint start ode
  intro t w hw
  have pos (s : ℝ) (hs : 0 ≤ s) : MeasurePreserving (φ s) (ensemble w) (ensemble w) :=
    lorentz_preserves (J := fun u x => J x u)
      (A := fun u x => fderiv ℝ (lorentz k B) (φ u x)) start ode
      (fun x => by rw [j0]; exact LinearMap.toMatrix'_id)
      (fun _ _ => (hf.differentiable one_ne_zero _).hasFDerivAt)
      (fun x u => jac_variation (var x u)) s (bij s) (fun x => diff x s hs) hw
  rcases le_total 0 t with ht|ht
  · exact pos t ht
  have p := pos (-t) (neg_nonneg.mpr ht)
  have m : Measurable (φ t) := (joint.comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨m,?_⟩
  calc
    _ = Measure.map (φ t) (Measure.map (φ (-t)) (ensemble w)) := congrArg _ p.map_eq.symm
    _ = ensemble w := by
      rw [Measure.map_map m p.measurable,show φ t ∘ φ (-t) = id from funext
        (fun x => by simpa using inv (-t) x),Measure.map_id]

end PlasmaLean.Circular.Liouville
