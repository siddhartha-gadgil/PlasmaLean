/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothSuspension
public import PlasmaLean.Theory.Contract.IrrationalEmbedding
public import PlasmaLean.Design.CircularIrrationalShift
public import PlasmaLean.Design.CircularTorusFlow
public import PlasmaLean.Theory.Fields.FormFluxSurfaceEmbedded

/-! # Arbitrarily small twice differentiably embedded irrational field tori -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}


open Forms Contract CircleEquation

/-- The amplitude may change without changing the torus or its slope. -/
def IrrationalTorus (p : Poly) (R z : ℝ → ℝ → ℝ) (ι : ℝ) : Prop :=
  Irrational ι ∧ (∀ L : ℝ, 0 < L → FieldTorus (L • target p) R z ι) ∧
    InjectiveModPeriods R z ∧ Topology.IsClosedEmbedding (torusEmb R z) ∧ EmbeddedTorus R z

def torusRadius (R z : ℝ → ℝ → ℝ) (x : ℝ × ℝ) :=
  Metric.infDist (torusMap R z x) PhaseData.mirrorAxis

theorem small_torus (F : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    {τ : ℝ} (ht : τ ≠ 0) (rot : F.RotatingSections τ) {ε : ℝ} (he : 0 < ε) :
    ∃ (R z : ℝ → ℝ → ℝ) (ι : ℝ), IrrationalTorus p R z ι ∧
      ∀ x, torusRadius R z x ∈ Ioo 0 ε := by
  obtain ⟨U,hu,inj⟩ := F.turn_inj hh hp
  have good := (eventually_mem_set.mpr hu).and (F.solution.and
    ((F.turn_shift hh hp).and ((F.turn_regular hh hp 2).and (F.small hh hp (ε/2) (by positivity)))))
  obtain ⟨K,sub,reg,s,r,Z,hs,hf,cz,pz,iz,fr,action⟩ := rot _ good
  have front (x : ℝ) : Z x ∈ frontier K := fr.symm ▸ mem_range_self x
  have ok (x : ℝ) := sub (reg.compact.isClosed.frontier_subset (front x))
  let ι := shift τ s r / (2*π)
  let Y := F.suspend Z ι
  let R := fun x φ => 1+(Y x φ).1
  let z := fun x φ => (Y x φ).2
  have d : TurnData F Z ι := by
    refine ⟨cz.continuous,?_,fun x => (ok x).2.2.1,fun x t ht => ((ok x).2.2.2.1 t ht).of_le (by norm_num),
      fun x t h => ((ok x).2.1.2 t (Ioo_subset_Icc_self h)).1⟩
    intro x
    rw [action,show 2*π*ι = shift τ s r from mul_div_cancel₀ _ two_pi_pos.ne']
  have pr (x φ : ℝ) : 0 < R x φ :=
    ((ok (x-turnAngle φ*ι)).2.1.2 _ (Ioo_subset_Icc_self (turn_open φ))).2.1
  have ha (x φ : ℝ) : 0 < angular φ (field p (φ,Y x φ)) := by
    have per : Function.Periodic (fun t => angular t (field p (t,Y x φ))) (2*π) := by
      intro t
      simp only [field,position,circle,angular,sin_add_two_pi,cos_add_two_pi]
    have eq : angular (turnAngle φ) (field p (turnAngle φ,Y x φ)) =
        angular φ (field p (φ,Y x φ)) := per.sub_zsmul_eq (toIcoDiv two_pi_pos 0 φ)
    rw [← eq]
    exact lt_trans (by norm_num : (0:ℝ) < 1/2)
      ((ok (x-turnAngle φ*ι)).2.1.2 _ (Ioo_subset_Icc_self (turn_open φ))).2.2
  have per (x φ : ℝ) : Y (x+2*π) φ = Y x φ := by
    unfold Y suspend
    rw [add_sub_right_comm,pz]
  have tor (L : ℝ) (hl : 0 < L) : FieldTorus (L • target p) R z ι :=
    field_torus hl d.continuous per (F.suspend_period Z ι) pr ha d.deriv
  have tp := (tor 1 one_pos).periodicTorus
  have inject : InjectiveModPeriods R z := by
    apply (tp.injectiveModPeriods_iff_sections pr).mpr
    intro x y t hr hz
    have eq : Y y t = Y x t := Prod.ext (add_left_cancel hr).symm hz.symm
    have lab := inj _ (turn_open t) (ok (y-turnAngle t*ι)).1 (ok (x-turnAngle t*ι)).1 eq
    obtain ⟨n,hn⟩ := iz _ _ lab
    rw [zsmul_eq_mul,mul_comm (n:ℝ)] at hn
    exact ⟨n,by linarith⟩
  have sm := d.smooth_suspend cz (fun x => (ok x).2.2.2.1)
  have irr : Irrational ι := hf.irrational_shift ht hs
  have emb : EmbeddedTorus R z := by
    apply (tor 1 one_pos).embedded_of_injective_irrational inject irr
      (contDiff_const.add sm.fst) sm.snd
    intro x φ
    have vac : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
    have mem : cylPoint (R x φ) φ (z x φ) ∈ domain := by
      unfold R z
      rw [cyl_position]
      exact position_mem _ _ _ (pr x φ)
    rw [one_smul]
    exact (vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds mem)).of_le (by norm_num)
  refine ⟨R,z,ι,⟨irr,tor,inject,tp.isClosedEmbedding_torusEmb inject,emb⟩,?_⟩
  rintro ⟨x,t⟩
  change Metric.infDist (cylPoint (1+(Y x t).1) t (Y x t).2) PhaseData.mirrorAxis ∈ _
  rw [cyl_position]
  have mem := Ioo_subset_Icc_self (turn_open t)
  constructor
  · apply lt_of_lt_of_le _ (PhaseData.plane_le_radius t (Y x t) (pr x t))
    apply norm_pos_iff.mpr
    intro zero
    have e := inj _ (turn_open t) (ok (x-turnAngle t*ι)).1 (mem_of_mem_nhds hu)
      (zero.trans (F.zero _ mem).symm)
    exact (front _).2 (e.symm ▸ mem_interior_iff_mem_nhds.mpr reg.around)
  · rw [PhaseData.axis_distance t (Y x t) (pr x t)]
    have small : ‖Y x t‖ < ε/2 := (ok (x-turnAngle t*ι)).2.2.2.2 _ mem
    rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs] at small
    apply (Real.sqrt_lt (by positivity) he.le).mpr
    nlinarith [sq_lt_sq.mpr (small.1.trans_le (le_abs_self _)),
      sq_lt_sq.mpr (small.2.trans_le (le_abs_self _))]

end PlasmaLean.Circular.Construction.Flow
