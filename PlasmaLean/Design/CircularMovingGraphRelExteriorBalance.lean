/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelExteriorStream

/-! # Local Kato inequality on arbitrary prefixes with prescribed forces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field}
    {x₀ : Total} {f : ℝ → Total}
    {φ χ : Weight}

variable {ψ : ℝ × Space → ℝ} {Y : Profile} {S α : ℝ}

theorem common_radius (R : ℝ) (s : ∀ i, HasCompactSupport (χ i))
    (sy : ∀ i, HasCompactSupport (Y i)) :
    ∃ L : ℝ, R ≤ L ∧ (∀ t z, L < ‖z.2.2‖ → eval χ t z = 0) ∧
      ∀ t y, L < ‖y.2‖ → value Y t y = 0 := by
  obtain ⟨A,g⟩ := (isCompact_iUnion fun i => (s i).isCompact).isBounded.subset_closedBall 0
  obtain ⟨B,j⟩ := (isCompact_iUnion fun i => (sy i).isCompact).isBounded.subset_closedBall 0
  refine ⟨max R (max A B),le_max_left _ _,?_,?_⟩
  · intro t z hz
    by_contra h
    have l : ‖(t,z.1,z.2.2)‖ ≤ A :=
      mem_closedBall_zero_iff.mp (g (mem_iUnion.mpr ⟨z.2.1,subset_tsupport _ h⟩))
    exact hz.not_ge ((norm_snd_le (z.1,z.2.2)).trans ((norm_snd_le (t,z.1,z.2.2)).trans
      (l.trans ((le_max_left A B).trans (le_max_right _ _)))))
  intro t y hy
  by_contra h
  have l : ‖(t,y.2)‖ ≤ B := mem_closedBall_zero_iff.mp
    (j (mem_iUnion.mpr ⟨y.1,subset_tsupport _ h⟩))
  exact hy.not_ge ((norm_snd_le (t,y.2)).trans (l.trans
    ((le_max_right A B).trans (le_max_right _ _))))

theorem aggregate {X Z W E : ℝ → ℝ} {B C : ℝ} (p : 0 ≤ S)
    (cx : Continuous X) (cz : Continuous Z) (cw : Continuous W) (ce : Continuous E)
    (k : X S ≤ X 0 + (∫ t in (0:ℝ)..S, Z t) + ∫ t in (0:ℝ)..S, W t)
    (z : ∀ t ∈ Ioo 0 S, Z t ≤ B * X t + C * E t)
    (w : ∀ t ∈ Ioo 0 S, W t ≤ -α * X t) :
    X S + (α-B) * (∫ t in (0:ℝ)..S, X t) ≤ X 0 + C * ∫ t in (0:ℝ)..S, E t := by
  have g := intervalIntegral.integral_mono_on_of_le_Ioo p
    (cz.intervalIntegrable 0 S (μ:=volume))
    (((cx.const_mul B).add (ce.const_mul C)).intervalIntegrable ..) z
  have j := intervalIntegral.integral_mono_on_of_le_Ioo p
    (cw.intervalIntegrable 0 S (μ:=volume)) ((cx.const_mul (-α)).intervalIntegrable ..) w
  simp only [Pi.add_apply] at g
  rw [intervalIntegral.integral_add ((cx.const_mul B).intervalIntegrable ..)
    ((ce.const_mul C).intervalIntegrable ..),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at g
  rw [intervalIntegral.integral_const_mul] at j
  linarith

theorem cutoff_balance (r : Solves (transport m q pm D H 1) (ρ+δ⁻¹) (a.gain h δ) x₀ T f)
    (p : 0 ≤ S) (lt : S ≤ T) (pd : 0 < δ)
    (cy : ∀ i, ContDiff ℝ 1 (Y i)) (rad : Radial Y)
    {b : Species.Momentum → ℝ} (ib : Integrable b Species.μ)
    (eb : ∀ t E y, |electric Y q t E y| ≤ b y * ‖E‖)
    {V : ℝ → Cell} (v : ∀ t ∈ Icc 0 S, ⇑(V t) =ᵐ[Species.μ] value Y t)
    (ode : ∀ t ∈ Ioo 0 S, ∀ᵐ y ∂Species.μ, dt Y t y = G t (V t) y - ρ * V t y)
    (c : ContDiff ℝ 1 ψ) (s : HasCompactSupport ψ)
    (bound : ∀ t ∈ Ioo 0 S, ∀ x v, ‖v‖ ≤ 1 → fderiv ℝ ψ (t,x) (1,v) ≤ -α * ψ (t,x))
    (cc : ∀ i, ContDiff ℝ 1 (χ i)) (sc : ∀ i, HasCompactSupport (χ i))
    (e : ∀ t x, ψ (t,x) ≠ 0 → Matches χ Y t x)
    (w : ∀ i, ContDiff ℝ 1 (φ i)) (j : ∀ i, HasCompactSupport (φ i))
    (cut : ∀ t, Cut φ (fun x => ψ (t,x)) t R)
    (radw : ∀ t i x p q, ‖p‖ = ‖q‖ → φ i (t,x,p) = φ i (t,x,q))
    (eq : ∀ i t x p, ‖p‖ ≤ R → φ i =ᶠ[𝓝 (t,x,p)] fun z => ψ (z.1,z.2.1))
    (off : ∀ t ∈ Icc 0 S, ∀ᵐ z ∂ν, R < ‖z.2.2‖ → f t z = 0)
    (oc : ∀ t z, R < ‖z.2.2‖ → eval χ t z = 0)
    (ov : ∀ t y, R < ‖y.2‖ → value Y t y = 0) :
    ContinuousOn (wdist ψ f V) (Icc 0 S) ∧
    wdist ψ f V S + (α-((a.K:ℝ)+ρ)) * (∫ t in (0:ℝ)..S, wdist ψ f V t) ≤
      wdist ψ f V 0 + (∫ y, b y ∂Species.μ) * ∫ t in (0:ℝ)..S, ∫ x, ‖D.val t x‖ * ψ (t,x) := by
  have d : Test χ := ⟨fun i => (cc i).continuous,sc⟩
  have y : Test φ := ⟨fun i => (w i).continuous,j⟩
  have l := stream_test m q D H cc sc pm
  let U := fun t => absolute (f t - d.density t)
  let Z := fun t => absolute (residual a h δ f d.density l.density t)
  let X := fun t => moment φ t (U t)
  have cu : Continuous U := absolute_cont.comp (r.cont.sub d.density_cont)
  have cz : Continuous Z := absolute_cont.comp (residual_cont r d.density_cont l.density_cont)
  have cx : Continuous X := y.continuous_moment cu
  have out (t) (ht : t ∈ Icc 0 S) : ∀ᵐ y ∂Species.μ, R < ‖y.2‖ → V t y = 0 := by
    filter_upwards [v t ht] with u a h
    exact a.trans (ov t _ h)
  have ex : EqOn X (wdist ψ f V) (Icc 0 S) :=
    fun t ht => distance_moment (cut t) y d (e t) (v t ht) (out t ht) (off t ht)
  refine ⟨cx.continuousOn.congr ex.symm,?_⟩
  rw [← ex (show S ∈ Icc 0 S from ⟨p,le_rfl⟩),← ex (show (0:ℝ) ∈ Icc 0 S from ⟨le_rfl,p⟩),
    ← intervalIntegral.integral_congr (show EqOn X (wdist ψ f V) (uIcc 0 S) by
      rwa [uIcc_of_le p])]
  obtain ⟨ie,ce⟩ := electric_integrals D c.continuous s
  apply aggregate p cx (y.continuous_moment cz) ((stream_test m q D H w j pm).continuous_moment cu) ce
  · exact kato r p lt pd cc sc w j (fun t _ z => ((cut t).bounds z).1) (fun t _ => radw t)
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    exact residual_moment a h m pm D H δ f cc sc cy rad ib eb (ode t ht)
      y (cut t) (e t) (v t ht') (out t ht') (off t ht') (ie t)
  intro t ht
  apply stream_moment m q pm D H c w j (fun i => eq i t) (bound t ht)
  filter_upwards [off t (Ioo_subset_Icc_self ht),d.density_ae t,
    Lp.coeFn_sub (f t) (d.density t)] with z g k u h
  rw [u,Pi.sub_apply,g h,k,oc t z h,sub_zero]
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Exterior
