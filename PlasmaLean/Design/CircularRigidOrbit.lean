/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermConstruction
public import PlasmaLean.Design.CircularDenseTurns

/-! # Rigidity of coincident points under an irrational shift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Set

theorem orbit_equal {E : Type} [MetricSpace E] {P : E → E} {Z Y : ℝ → E} {Ω : ℝ}
    (irr : Irrational (Ω/(2*π))) (cz : Continuous Z) (cy : Continuous Y)
    (pz : Function.Periodic Z (2*π)) (py : Function.Periodic Y (2*π))
    (rz : ∀ x, P (Z x) = Z (x+Ω)) (ry : ∀ x, P (Y x) = Y (x+Ω))
    {a b : ℝ} (eq : Z a = Y b) : ∀ t : ℝ, Z (a+t) = Y (b+t) := by
  let _ : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have hd : DenseRange (fun n : ℕ => n • (Ω : AddCircle (2*π))) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr irr)
  have iter (n : ℕ) : Z (a+n • Ω) = Y (b+n • Ω) := by
    induction n with
    | zero => simpa using eq
    | succ n ih => rw [succ_nsmul,← add_assoc,← add_assoc,← rz,← ry,ih]
  intro t
  by_contra ne
  let U := {x : ℝ | Z (a+x) ≠ Y (b+x)}
  have op : IsOpen U := isOpen_ne_fun (cz.comp (continuous_const.add continuous_id))
    (cy.comp (continuous_const.add continuous_id))
  have openU : IsOpen ((fun x : ℝ => (x : AddCircle (2*π))) '' U) :=
    QuotientAddGroup.isOpenMap_coe U op
  obtain ⟨n,x,hx,ex⟩ := hd.exists_mem_open openU ⟨_,t,ne,rfl⟩
  change (x : AddCircle (2*π)) = n • (Ω : AddCircle (2*π)) at ex
  rw [← AddCircle.coe_nsmul] at ex
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp ex)
  apply hx
  rw [show x = n • Ω + k • (2*π) by rw [hk]; abel,← add_assoc,← add_assoc,
    (pz.zsmul k) _,(py.zsmul k) _,iter]

end PlasmaLean.Circular.Construction.Flow
