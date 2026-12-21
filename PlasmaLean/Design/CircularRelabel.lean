/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothSuspension
public import PlasmaLean.Design.CircularTorusFlow
public import PlasmaLean.Theory.Contract.IrrationalEmbedding
public import PlasmaLean.Theory.Fields.FormFluxSurfaceEmbedded

/-! # Reversing and shearing the poloidal coordinate by an integer winding -/

public section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control Forms Contract
open scoped Topology

theorem relabel_torus {p : Poly} {Y : ℝ → ℝ → Plane} {ι : ℝ}
    (hh : IsHarmonic p) (irr : Irrational ι) (k : ℤ)
    (sm : ContDiff ℝ 2 (Function.uncurry Y))
    (px : ∀ x φ, Y (x+2*π) φ = Y x φ) (py : ∀ x φ, Y x (φ+2*π) = Y x φ)
    (pr : ∀ x φ, 0 < 1+(Y x φ).1)
    (ha : ∀ x φ, 0 < angular φ (field p (φ,Y x φ)))
    (inj : ∀ x y φ, Y x φ = Y y φ → ∃ n : ℤ, x = y + n • (2*π))
    (dy : ∀ x φ, HasDerivAt (fun t => Y (x+t*ι) (φ+t)) (speed p φ (Y x φ)) 0) :
    let R := fun x φ : ℝ => 1+(Y (k*φ-x) φ).1
    let z := fun x φ : ℝ => (Y (k*φ-x) φ).2
    Irrational ((k:ℝ)-ι) ∧ (∀ L : ℝ, 0 < L → FieldTorus (L • target p) R z (k-ι)) ∧
    InjectiveModPeriods R z ∧ Topology.IsClosedEmbedding (torusEmb R z) ∧ EmbeddedTorus R z := by
  intro R z
  let Z := fun x φ : ℝ => Y (k*φ-x) φ
  have sz : ContDiff ℝ 2 (Function.uncurry Z) :=
    sm.comp (f := fun p : ℝ × ℝ => (k*p.2-p.1,p.2)) (by fun_prop)
  have pz (x φ : ℝ) : Z (x+2*π) φ = Z x φ := by
    unfold Z
    rw [← px _ φ,show k*φ-(x+2*π)+2*π = k*φ-x by ring]
  have qz (x φ : ℝ) : Z x (φ+2*π) = Z x φ := by
    have h : Function.Periodic (fun y => Y y φ) (2*π) := fun y => px y φ
    unfold Z
    rw [py,show k*(φ+2*π)-x = k*φ-x + k • (2*π) by rw [zsmul_eq_mul]; ring]
    exact h.zsmul k _
  have rz (x φ : ℝ) : 0 < R x φ := pr _ _
  have tor (L : ℝ) (hl : 0 < L) : FieldTorus (L • target p) R z (k-ι) := by
    apply field_torus (Y := Z) hl sz.continuous pz qz rz (fun x φ => ha _ _)
    intro x φ
    convert dy (k*φ-x) φ using 1
    funext t
    unfold Z
    rw [show k*(φ+t)-(x+t*(k-ι)) = k*φ-x+t*ι by ring]
  have hi : Irrational ((k:ℝ)-ι) := by
    rintro ⟨q,hq⟩
    apply irr
    refine ⟨(k:ℚ)-q,?_⟩
    push_cast
    linarith
  have tp := (tor 1 one_pos).periodicTorus
  have inject : InjectiveModPeriods R z := by
    apply (tp.injectiveModPeriods_iff_sections rz).mpr
    intro x y φ hr hz
    have eq : Y (k*φ-x) φ = Y (k*φ-y) φ := Prod.ext (add_left_cancel hr) hz
    obtain ⟨n,hn⟩ := inj _ _ _ eq
    rw [zsmul_eq_mul,mul_comm (n:ℝ)] at hn
    exact ⟨n,by linarith⟩
  refine ⟨hi,tor,inject,tp.isClosedEmbedding_torusEmb inject,?_⟩
  apply (tor 1 one_pos).embedded_of_injective_irrational inject hi
    (contDiff_const.add sz.fst) sz.snd
  intro x φ
  have vac : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  have mem : cylPoint (R x φ) φ (z x φ) ∈ domain := by
    unfold R z
    rw [cyl_position]
    exact position_mem _ _ _ (rz x φ)
  rw [one_smul]
  exact (vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds mem)).of_le (by norm_num)

end PlasmaLean.Circular.Construction.Flow
