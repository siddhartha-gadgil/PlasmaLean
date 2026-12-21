/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmallTwist

/-! # The small twist lift in a chart with a smooth local inverse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {A B τ : ℝ}

theorem MagneticTwist.small_twist_smooth {g : Flow p (2*π)} (h : g.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega)
    {l : ℝ} (hl : 0 < l) (u : ℝ) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (E : ℝ → Plane → Plane),
      (0:Plane) ∈ e.source ∧ e 0 = 0 ∧
      HasStrictFDerivAt (e : Plane → Plane) (ContinuousLinearMap.id ℝ Plane) 0 ∧
      (∀ᶠ z in 𝓝 (0:Plane), ContDiffAt ℝ 17 (e.symm : Plane → Plane) z) ∧
      ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ s : ℝ in 𝓝[≠] 0,
        SmallError n ε l u (E s) ∧
        g.Represents e A B s l u (twistStep τ s (E s)) ∧
        MeetsGraphs l u (twistStep τ s (E s)) := by
  obtain ⟨e,D,src,h0,ce,d,per,cd,step⟩ := h.strip_smooth hh hp hA hB ha hb hd hl u
  have tgt : (0:Plane) ∈ e.target := h0 ▸ e.map_source src
  have iz : e.symm 0 = 0 := by simpa only [h0] using e.left_inv src
  have ci : ContDiffAt ℝ 17 (e.symm : Plane → Plane) 0 :=
    e.contDiffAt_symm (f₀' := ContinuousLinearEquiv.refl ℝ Plane) tgt
      (by rw [iz]; exact d.hasFDerivAt) (ce 17).contDiffAt
  refine ⟨e,fun s z => s • D (s,z),src,h0,d,ci.eventually (by norm_num),?_⟩
  intro n ε he
  have sm := small_family (f := D) (S := Icc 0 (2*π) ×ˢ Icc l u) n
    (isCompact_Icc.prod isCompact_Icc) (fun x hx => cd n x hx.2) ε he
  filter_upwards [step,sm.filter_mono nhdsWithin_le_nhds] with s hs hc
  exact ⟨⟨fun x => congrArg (s • ·) (per s x),hc⟩,hs⟩

end PlasmaLean.Circular.Construction.Flow
