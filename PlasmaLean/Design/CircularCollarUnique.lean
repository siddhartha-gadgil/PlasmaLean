/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyConstruction
public import PlasmaLean.Design.CircularStackFlat
public import PlasmaLean.Design.CircularStackAnalytic
public import PlasmaLean.Theory.Fields.Subharmonic

/-! # Vacuum uniqueness from a local immersed patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy
open Fields

open Set Filter Topology Vacuum PlasmaLean.Circular.CoilControl

private theorem patch_flat {K : Plane → Space} {B : Space → Space} {Ω : Set Space}
    (ds : Differentiable ℝ K) (imm : ∀ p, Function.Injective (fderiv ℝ K p))
    {x : Plane} (mem : K x ∈ Ω) (vac : VacuumField Ω B)
    (zero : ∀ᶠ y in 𝓝 x, B (K y) = 0) (n : ℕ) : iteratedFDeriv ℝ n B (K x) = 0 := by
  induction n generalizing B with
  | zero =>
    apply ContinuousMultilinearMap.ext
    intro v
    simp [iteratedFDeriv_zero_apply,zero.self_of_nhds]
  | succ n ih =>
    have an := vacuum_analytic vac
    have flat : ∀ᶠ y in 𝓝 x, fderiv ℝ B (K y) = 0 := by
      filter_upwards [eventually_eventually_nhds.mpr zero,
        (ds.continuous.tendsto x) (vac.isOpen.mem_nhds mem)] with y hy my
      have d := (an _ my).differentiableAt.hasFDerivAt.comp y (ds y).hasFDerivAt
      have e := d.unique ((hasFDerivAt_const (0 : Space) y).congr_of_eventuallyEq hy)
      exact rank_zero _ _ (imm y) (fun v => DFunLike.congr_fun e v)
        (vac.div_eq_zero _ my) (vac.curl_eq_zero _ my)
    apply ContinuousMultilinearMap.ext
    intro v
    let u := v (Fin.last n)
    let ev := ContinuousLinearMap.apply ℝ Space u
    have z : iteratedFDeriv ℝ n (ev ∘ fderiv ℝ B) (K x) = 0 :=
      ih (vacuum_direction an vac u) (flat.mono fun y hy => by simp [hy])
    rw [ev.iteratedFDeriv_comp_left (n := (n : WithTop ℕ∞)) (an _ mem).fderiv.contDiffAt le_rfl] at z
    rw [iteratedFDeriv_succ_apply_right]
    exact DFunLike.congr_fun z (Fin.init v)

theorem vacuum_agree {K : Plane → Space} {B C : Space → Space} {Ω : Set Space}
    (conn : IsPreconnected Ω) (v : VacuumField Ω B) (w : VacuumField Ω C)
    (ds : Differentiable ℝ K) (imm : ∀ p, Function.Injective (fderiv ℝ K p))
    {x : Plane} (mem : K x ∈ Ω) (eq : ∀ᶠ y in 𝓝 x, B (K y) = C (K y)) : EqOn B C Ω := by
  have zero : ∀ᶠ y in 𝓝 x, (B-C) (K y) = 0 := eq.mono fun _ h => sub_eq_zero.mpr h
  have h := vacuum_flat_unique conn (v.sub w) mem (patch_flat ds imm mem (v.sub w) zero)
  exact fun _ hy => sub_eq_zero.mp (h hy)

end PlasmaLean.Circular.Construction.Flow.Cauchy
