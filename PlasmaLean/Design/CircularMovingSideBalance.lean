/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSideWeak

/-! # Stress balance with the vacuum equations imposed only in each open region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Stress
open Fields Vacuum

open PolynomialField Design.RationalStellarator Forms Contract Rotation Harmonic Axis Control
open Set Filter Topology MeasureTheory PhaseData Fields.QSRank
open scoped Classical

/-- The extension to U is C¹, with the vacuum equations imposed only in D. -/
structure SideVacuum (U D : Set Space) (B : Space → Space) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ 1 B U
  div_eq_zero : ∀ x ∈ D, fieldDiv B x = 0
  curl_eq_zero : ∀ x ∈ D, fieldCurl B x = 0

theorem SideVacuum.row_div {Ω D : Set Space} {B : Space → Space} (vac : SideVacuum Ω D B)
    {x : Space} (hx : x ∈ D) (ho : x ∈ Ω) (μ p : ℝ) (v : Space) : fieldDiv (row μ p v ∘ B) x = 0 := by
  have d := ((vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds ho)).differentiableAt one_ne_zero).hasFDerivAt
  have a := (d.norm_sq.const_smul ((2*μ)⁻¹)).const_add p
  have b := ((innerSL ℝ v).hasFDerivAt.comp x d).const_smul μ⁻¹
  have c : DifferentiableAt ℝ (fun _ : Space => v) x := differentiableAt_const _
  have split : row μ p v ∘ B = (fun y => (p + (2*μ)⁻¹ • ‖B y‖^2) • v) -
      (fun y => (μ⁻¹ • ((innerSL ℝ v) ∘ B) y) • B y) := by
    funext y
    simp [row,div_eq_inv_mul]
  erw [split,fieldDiv,fderiv_sub (a.differentiableAt.smul c) (b.differentiableAt.smul d.differentiableAt),
    divOp_sub,← fieldDiv,← fieldDiv,fieldDiv_smul a.differentiableAt c,
    fieldDiv_smul b.differentiableAt d.differentiableAt,vac.div_eq_zero x hx,along,along,
    a.fderiv,b.fderiv]
  have sym := inner_apply_symm_of_curlOp_eq_zero (vac.curl_eq_zero x hx) v (B x)
  simp [fieldDiv,divOp]
  rw [real_inner_comm _ (B x),sym,real_inner_comm v]
  ring

variable {R z S w : ℝ → ℝ → ℝ} {U V W : Set Space} {F G H : Space → Space}

/-- Both pressure jumps use the same middle field throughout the closed shell. -/
theorem stack_balance_side (d : StackDomains R z S w U V W)
    (vf : SideVacuum U (core R z) F)
    (vg : SideVacuum V (core S w \ closure (core R z)) G)
    (vh : SideVacuum W (W \ closure (core S w)) H)
    (tf : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = F (torusMap R z y))
    (tgi : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = G (torusMap R z y))
    (tgo : ∀ y, ∃ v, fderiv ℝ (torusMap S w) y v = G (torusMap S w y))
    (th : ∀ y, ∃ v, fderiv ℝ (torusMap S w) y v = H (torusMap S w y))
    {μ p q r : ℝ} (pm : 0 < μ)
    (ji : ∀ y, ‖G (torusMap R z y)‖^2 = ‖F (torusMap R z y)‖^2 + 2*μ*(p-q))
    (jo : ∀ y, ‖H (torusMap S w y)‖^2 = ‖G (torusMap S w y)‖^2 + 2*μ*(q-r)) :
    Equilibrium (core S w ∪ W) μ
      ((core R z).piecewise (fun _ => p) ((core S w).piecewise (fun _ => q) (fun _ => r)))
      ((core R z).piecewise F ((core S w).piecewise G H)) := by
  have a := vf.contDiffOn
  have b := vg.contDiffOn
  have c := vh.contDiffOn
  constructor
  · refine weak_stack_side d vf.isOpen vg.isOpen vh.isOpen a b c
      vf.div_eq_zero vg.div_eq_zero vh.div_eq_zero ?_ ?_
    · intro y
      obtain ⟨s,hs⟩ := tf y
      obtain ⟨t,ht⟩ := tgi y
      exact ⟨s-t,by rw [map_sub,hs,ht]⟩
    · intro y
      obtain ⟨s,hs⟩ := tgo y
      obtain ⟨t,ht⟩ := th y
      exact ⟨s-t,by rw [map_sub,hs,ht]⟩
  intro v
  have eq : (fun x => row μ ((core R z).piecewise (fun _ => p)
      ((core S w).piecewise (fun _ => q) (fun _ => r)) x) v
      ((core R z).piecewise F ((core S w).piecewise G H) x)) =
      (core R z).piecewise (row μ p v ∘ F)
        ((core S w).piecewise (row μ q v ∘ G) (row μ r v ∘ H)) := by
    funext x
    by_cases hx : x ∈ core R z
    · simp [hx,piecewise]
    by_cases hy : x ∈ core S w <;> simp [hx,hy,piecewise]
  rw [eq]
  exact weak_stack_side d vf.isOpen vg.isOpen vh.isOpen
    ((row_smooth μ p v).comp_contDiffOn a) ((row_smooth μ q v).comp_contDiffOn b)
    ((row_smooth μ r v).comp_contDiffOn c)
    (fun _ hx => vf.row_div hx (d.first (subset_closure hx)) μ p v)
    (fun _ hx => vg.row_div hx (d.middle ⟨subset_closure hx.1,fun m => hx.2 (subset_closure m)⟩) μ q v)
    (fun _ hx => vh.row_div hx hx.1 μ r v)
    (fun y => row_jump pm (ji y) (tf y) (tgi y) v)
    (fun y => row_jump pm (jo y) (tgo y) (th y) v)

end PlasmaLean.Circular.Construction.Flow.Stress
