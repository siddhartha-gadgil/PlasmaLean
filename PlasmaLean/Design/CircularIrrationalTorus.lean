/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRelabel
public import PlasmaLean.Design.CircularRelabelPressure
public import PlasmaLean.Design.CircularPhysicalAngle
public import PlasmaLean.Theory.Contract.IrrationalEmbedding
public import PlasmaLean.Design.CircularIrrationalShift
public import PlasmaLean.Design.CircularTorusFlow
public import PlasmaLean.Theory.Fields.FormFluxSurfaceEmbedded

/-! # Arbitrarily small irrational field tori with a pressure primitive -/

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
    InjectiveModPeriods R z ∧ Topology.IsClosedEmbedding (torusEmb R z) ∧ EmbeddedTorus R z ∧
    1/3 ≤ |ι| ∧ (∃ Θ, PoloidalAngle R z (fun _ => 1) (fun _ => 0) Θ) ∧
    PressurePrimitive p (torusMap R z) ι

def torusRadius (R z : ℝ → ℝ → ℝ) (x : ℝ × ℝ) :=
  Metric.infDist (torusMap R z x) PhaseData.mirrorAxis

theorem small_torus_with (F : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    {τ : ℝ} (ht : τ ≠ 0) {Q : ℝ → ℝ → (ℝ → Plane) → Prop}
    (rot : F.RotatingSectionsWith τ Q) {ε : ℝ} (he : 0 < ε)
    {V : Set Plane} (hv : V ∈ 𝓝 0) :
    ∃ (R z : ℝ → ℝ → ℝ) (ι : ℝ), IrrationalTorus p R z ι ∧
      (∃ (s r : ℝ) (k : ℤ) (Z : ℝ → Plane), s ≠ 0 ∧ GoodFrequency τ s r ∧
        let α := shift τ s r / (2*π)
        Q s r Z ∧ ι = k - α ∧ TurnData F Z α ∧ Function.Periodic Z (2*π) ∧
        ContDiff ℝ 17 Z ∧ (∀ x, Z x ∈ V) ∧
        R = (fun x t => 1+(F.suspend Z α (k*t-x) t).1) ∧
        z = (fun x t => (F.suspend Z α (k*t-x) t).2)) ∧ ∀ x, torusRadius R z x ∈ Ioo 0 ε := by
  obtain ⟨U,hu,inj⟩ := F.turn_inj hh hp
  have good := (eventually_mem_set.mpr hu).and (F.solution.and
    ((F.turn_shift hh hp).and ((F.turn_regular hh hp 17).and (F.small hh hp (ε/2) (by positivity)))))
  obtain ⟨K,sub,reg,s,r,Z,hs,hf,margin,cz,pz,iz,⟨H,ch,ph,dir⟩,prop,fr,action⟩ := rot _ (good.and (eventually_mem_set.mpr hv))
  have front (x : ℝ) : Z x ∈ frontier K := fr.symm ▸ mem_range_self x
  have full (x : ℝ) := sub (reg.compact.isClosed.frontier_subset (front x))
  have ok (x : ℝ) := (full x).1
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
  have inject (x y t : ℝ) (eq : Y x t = Y y t) : ∃ n : ℤ, x = y + n • (2*π) := by
    have lab := inj _ (turn_open t) (ok (x-turnAngle t*ι)).1 (ok (y-turnAngle t*ι)).1 eq
    obtain ⟨n,hn⟩ := iz _ _ lab
    exact ⟨n,by linarith⟩
  have nz (x t : ℝ) : Y x t ≠ 0 := by
    intro zero
    have e := inj _ (turn_open t) (ok (x-turnAngle t*ι)).1 (mem_of_mem_nhds hu)
      (zero.trans (F.zero _ (Ioo_subset_Icc_self (turn_open t))).symm)
    exact (front _).2 (e.symm ▸ mem_interior_iff_mem_nhds.mpr reg.around)
  have at0 (x : ℝ) : Y x 0 = Z x := by
    change F.suspend Z ι x 0 = _
    rw [d.chart x _ ⟨neg_neg_of_pos two_pi_pos,two_pi_pos⟩,zero_mul,sub_zero]
    exact (ok x).2.1.1
  have sm := d.smooth_suspend cz (fun x => (ok x).2.2.2.1)
  have irr : Irrational ι := hf.irrational_shift ht hs
  obtain ⟨k,Θ,angle⟩ := physical_angle (Y := Y) d.continuous per (F.suspend_period Z ι)
    nz ch ph (s := s) (fun t => by rw [at0]; exact dir t)
  obtain ⟨irr',tor,ip,cl,emb⟩ := relabel_torus (Y := Y) hh irr k (sm.of_le (by norm_num)) per
    (F.suspend_period Z ι) pr ha inject d.deriv
  refine ⟨fun x t => R (k*t-x) t,fun x t => z (k*t-x) t,k-ι,
    ⟨irr',tor,ip,cl,emb,margin k,⟨Θ,angle⟩,
      relabel_pressure hf ht hs k sm per (F.suspend_period Z ι) pr ha d.deriv⟩,⟨s,r,k,Z,hs,hf,prop,rfl,d,pz,cz,fun x => (full x).2,rfl,rfl⟩,?_⟩
  suffices bound : ∀ x t, torusRadius R z (x,t) ∈ Ioo 0 ε from
    fun x => bound (k*x.2-x.1) x.2
  intro x t
  change Metric.infDist (cylPoint (1+(Y x t).1) t (Y x t).2) PhaseData.mirrorAxis ∈ _
  rw [cyl_position]
  have mem := Ioo_subset_Icc_self (turn_open t)
  constructor
  · exact (norm_pos_iff.mpr (nz x t)).trans_le (PhaseData.plane_le_radius t (Y x t) (pr x t))
  · rw [PhaseData.axis_distance t (Y x t) (pr x t)]
    have small : ‖Y x t‖ < ε/2 := (ok (x-turnAngle t*ι)).2.2.2.2 _ mem
    rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs] at small
    apply (Real.sqrt_lt (by positivity) he.le).mpr
    nlinarith [sq_lt_sq.mpr (small.1.trans_le (le_abs_self _)),
      sq_lt_sq.mpr (small.2.trans_le (le_abs_self _))]

theorem small_torus_section (F : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    {τ : ℝ} (ht : τ ≠ 0) (rot : F.RotatingSections τ) {ε : ℝ} (he : 0 < ε)
    {V : Set Plane} (hv : V ∈ 𝓝 0) :
    ∃ (R z : ℝ → ℝ → ℝ) (ι : ℝ), IrrationalTorus p R z ι ∧
      (∃ (s r : ℝ) (k : ℤ) (Z : ℝ → Plane), s ≠ 0 ∧ GoodFrequency τ s r ∧
        let α := shift τ s r / (2*π)
        ι = k - α ∧ TurnData F Z α ∧ Function.Periodic Z (2*π) ∧
        ContDiff ℝ 17 Z ∧ (∀ x, Z x ∈ V) ∧
        R = (fun x t => 1+(F.suspend Z α (k*t-x) t).1) ∧
        z = (fun x t => (F.suspend Z α (k*t-x) t).2)) ∧ ∀ x, torusRadius R z x ∈ Ioo 0 ε := by
  have all : F.RotatingSectionsWith τ (fun _ _ _ => True) := by
    intro U hu
    obtain ⟨K,sub,hk,s,r,Z,hs,hf,m,c,per,inj,dir,fr,act⟩ := rot U hu
    exact ⟨K,sub,hk,s,r,Z,hs,hf,m,c,per,inj,dir,trivial,fr,act⟩
  obtain ⟨R,z,ι,tor,⟨s,r,k,Z,hs,hf,_,data⟩,rad⟩ := small_torus_with F hh hp ht all he hv
  exact ⟨R,z,ι,tor,⟨s,r,k,Z,hs,hf,data⟩,rad⟩

theorem small_torus_shift (F : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    {τ : ℝ} (ht : τ ≠ 0) (rot : F.RotatingSections τ) {ε : ℝ} (he : 0 < ε) :
    ∃ (R z : ℝ → ℝ → ℝ) (ι : ℝ), IrrationalTorus p R z ι ∧
      (∃ (s r : ℝ) (k : ℤ), s ≠ 0 ∧ GoodFrequency τ s r ∧
        ι = k - shift τ s r / (2*π)) ∧ ∀ x, torusRadius R z x ∈ Ioo 0 ε := by
  obtain ⟨R,z,ι,tor,⟨s,r,k,_,hs,hf,eq,_⟩,rad⟩ :=
    small_torus_section F hh hp ht rot he (V := univ) univ_mem
  exact ⟨R,z,ι,tor,⟨s,r,k,hs,hf,eq⟩,rad⟩

theorem small_torus (F : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    {τ : ℝ} (ht : τ ≠ 0) (rot : F.RotatingSections τ) {ε : ℝ} (he : 0 < ε) :
    ∃ (R z : ℝ → ℝ → ℝ) (ι : ℝ), IrrationalTorus p R z ι ∧
      ∀ x, torusRadius R z x ∈ Ioo 0 ε := by
  obtain ⟨R,z,ι,tor,_,rad⟩ := small_torus_shift F hh hp ht rot he
  exact ⟨R,z,ι,tor,rad⟩

end PlasmaLean.Circular.Construction.Flow
