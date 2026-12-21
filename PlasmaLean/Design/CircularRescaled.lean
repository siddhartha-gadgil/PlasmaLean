/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothReturn
public import PlasmaLean.Design.CircularScaledImage
public import PlasmaLean.Theory.Circular.FourthFactor

/-! # Smooth blow-up of the magnetic return at zero launch radius -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {A B τ : ℝ}

theorem MagneticTwist.rescaled {g : Flow p (2*π)} (h : g.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (R : ℝ × Plane → Plane),
      (0:Plane) ∈ e.source ∧ e 0 = 0 ∧
      (∀ n : ℕ, ContDiff ℝ n (e : Plane → Plane)) ∧
      HasStrictFDerivAt (e : Plane → Plane) (ContinuousLinearMap.id ℝ Plane) 0 ∧
      AnalyticAt ℝ (e : Plane → Plane) 0 ∧
      (∀ z, ∀ n : ℕ, ContDiffAt ℝ n R (0,z)) ∧
      ∀ z : Plane, ∀ᶠ w in 𝓝 ((0:ℝ),z), w.1 • w.2 ∈ e.target ∧
        g.returnMap (e.symm (w.1 • w.2)) ∈ e.source ∧
        e (g.returnMap (e.symm (w.1 • w.2))) = w.1 • scaledImage A B τ R w := by
  obtain ⟨e,src,h0,ce,d,ae,cs,r⟩ := h.smooth_error hh hp hA hB ha hb hd
  let m : ℝ × Plane → Plane := fun w => w.1 • w.2
  have mz : ∀ z : Plane, m (0,z) = 0 := fun z => zero_smul ℝ z
  have cm : ∀ n : ℕ, ContDiff ℝ n m := by intro n; unfold m; fun_prop
  have c : ∀ z, ∀ n : ℕ, ContDiffAt ℝ n (g.cubicError e A B τ ∘ m) (0,z) := by
    intro z n
    apply ContDiffAt.comp _ _ (cm n).contDiffAt
    rw [mz]; exact cs n
  obtain ⟨R,hr,eq⟩ := fourth_factor c (rescale_limit r)
  refine ⟨e,R,src,h0,ce,d,ae,hr,?_⟩
  intro z
  have tgt : m (0,z) ∈ e.target := by rw [mz,← h0]; exact e.map_source src
  have iz : e.symm (m (0,z)) = 0 := by rw [mz]; simpa only [h0] using e.left_inv src
  have cr : ContinuousAt g.returnMap (e.symm (m (0,z))) := by
    rw [iz]; exact (g.return_smooth hh hp 1).continuousAt
  have ct := (cm 1).continuous.continuousAt (x := ((0:ℝ),z))
  have cl := (cr.comp (e.continuousAt_symm tgt)).comp ct
  have sr : (g.returnMap ∘ e.symm ∘ m) (0,z) ∈ e.source := by
    simp only [Function.comp_apply,iz]
    have gz : g.returnMap 0 = 0 := g.zero _ ⟨neg_le_self (by positivity),le_rfl⟩
    rwa [gz]
  filter_upwards [eq z,ct.eventually (e.open_target.mem_nhds tgt),
    cl.eventually (e.open_source.mem_nhds sr)] with w hw ht hs
  refine ⟨ht,hs,?_⟩
  simp only [Function.comp_apply,m,cubicError,monodromy_smul] at hw
  rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add] at hw
  rw [hw]
  ext <;> simp [scaledImage,tangentMap,energy,ellipseDot] <;> ring

end PlasmaLean.Circular.Construction.Flow
