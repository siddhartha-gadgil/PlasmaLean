/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularCubicOperator
public import PlasmaLean.Design.CircularCubicExpansion
public import PlasmaLean.Design.CircularNormalize

/-! # Cubic normalization of an actual full-turn map -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

private theorem cross_cubic {Q W : Plane → Plane} (hq : QuadraticMap Q) (hw : QuadraticMap W) :
    CubicMap (fun z => Q (monodromy z + W z) - Q (monodromy z) - Q (W z)) := by
  let β := fun x y => Q (x+y) - Q x - Q y
  let u := monodromy (1,0)
  let v := monodromy (0,1)
  let a := W (1,0)
  let b := W (1,1) - W (1,0) - W (0,1)
  let c := W (0,1)
  refine ⟨β u a,β u b + β v a,β u c + β v b,β v c,fun z => ?_⟩
  have e : monodromy z = z.1 • u + z.2 • v := by
    unfold u v
    rw [← monodromy_smul,← monodromy_smul,← monodromy_add]
    simp
  have w : W z = z.1^2 • a + (z.1*z.2) • b + z.2^2 • c := hw z
  let B := fun x y : Plane => (2*x.1*y.1) • Q (1,0) +
    (x.1*y.2+y.1*x.2) • (Q (1,1)-Q (1,0)-Q (0,1)) + (2*x.2*y.2) • Q (0,1)
  have be (x y : Plane) : β x y = B x y := by
    unfold β B
    rw [hq (x+y),hq x,hq y]
    simp only [Prod.fst_add,Prod.snd_add]
    module
  change β (monodromy z) (W z) = _
  simp only [be,e,w,B,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  module

variable {p : Poly}

theorem Normalizes.correct {g : Flow p (2*π)} {Q C H D : Plane → Plane}
    (h : g.Normalizes Q 0 C) (hh : CubicMap H)
    (hd : ∀ z, D z = C z + (H (monodromy z) - monodromy (H z))) :
    g.Normalizes Q H D := by
  refine ⟨h.1,hh.cont,hh.scale,fun z => ?_⟩
  rw [hd]
  have lim := (h.2.2.2 z).add (((hh.cont.tendsto _).comp (g.turn_limit z)).sub_const
    (monodromy (H z)))
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  change e ≠ 0 at he
  simp only [Pi.zero_apply,add_zero,Function.comp_apply,hh.scale,monodromy_add,monodromy_smul,
    smul_sub,smul_add,inv_smul_smul₀ (pow_ne_zero 3 he),inv_pow]
  abel

/-- The normalized cubic residual of the actual map is equivariant
under the linear return. Both coordinate corrections are polynomial. -/
theorem resonant (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∃ Q H D, g.Normalizes Q H D ∧ CubicMap H ∧ CubicMap D ∧
      ∀ z, D (monodromy z) = monodromy (D z) := by
  obtain ⟨W,V,hw,hv,h⟩ := g.cubic_expansion hh hp
  obtain ⟨Q,hq⟩ := g.normalize_formula hw h
  obtain ⟨H,D,hH,hD,e,d⟩ := cubic_split (hv.add (cross_cubic hq.1 hw))
  exact ⟨Q,H,D,hq.correct hH e,hH,hD,d⟩

end PlasmaLean.Circular.Construction.Flow
