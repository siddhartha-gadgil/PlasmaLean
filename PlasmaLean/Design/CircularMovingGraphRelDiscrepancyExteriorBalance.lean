/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorMoment

/-! # Squared phase distance on damped cones -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
open Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field}
    {x₀ : Total} {f : ℝ → Total}
    {φ χ : Weight}

variable {Y : Pulse.Exterior.Profile} {t : ℝ}

variable {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u₀ : MaxwellGroup.State}
  {u : History T} {L K C α : ℝ} {ψ : ℝ × Space → ℝ}

def squareMass (ψ : ℝ × Space → ℝ) (f : ℝ → Total) (V : ℝ → Cell) (t : ℝ) :=
  ∫ x, distSq (atPoint (f t) x) (V t) * ψ (t,x)

theorem balance (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (pd : 0 < δ) (cy : ∀ i, ContDiff ℝ 1 (Y i)) (sy : ∀ i, HasCompactSupport (Y i))
    (rad : Radial Y) (cost : Cost G ρ q Y L K C)
    {V : ℝ → Cell} (v : ∀ t ∈ Icc 0 T, ⇑(V t) =ᵐ[Species.μ] value Y t)
    (ode : ∀ t ∈ Ioo 0 T, ∀ᵐ y ∂Species.μ, dt Y t y = G t (V t) y - ρ * V t y)
    (c : ContDiff ℝ 1 ψ) (s : HasCompactSupport ψ) (pos : ∀ z, 0 ≤ ψ z)
    (bound : ∀ t ∈ Ioo 0 T, ∀ x v, ‖v‖ ≤ 1 → fderiv ℝ ψ (t,x) (1,v) ≤ -α * ψ (t,x))
    (off : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, L < ‖z.2.2‖ → f t z = 0)
    (mv : ∀ t ∈ Icc 0 T, MemLp (⇑(V t)) 2 Species.μ)
    (ov : ∀ t ∈ Icc 0 T, confined L (V t)) :
    ContinuousOn (squareMass ψ f V) (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, Integrable (fun x => distSq (atPoint (f t) x) (V t) * ψ (t,x))) ∧
    squareMass ψ f V T + (α-(1+K)) * (∫ t in (0:ℝ)..T, squareMass ψ f V t) ≤
      squareMass ψ f V 0 + C * ∫ t in (0:ℝ)..T, ∫ x, ‖(E k p u).val t x‖^2 * ψ (t,x) := by
  obtain ⟨χ,cc,sc,e⟩ := comparator sy cy s
  obtain ⟨R',lr,oc,_⟩ := common_radius L sc sy
  obtain ⟨φ,w,j,cut,radw,eq⟩ := Pulse.Exterior.window R' c s pos
  have d : Test χ := ⟨fun i => (cc i).continuous,sc⟩
  have y : Test φ := ⟨fun i => (w i).continuous,j⟩
  have l := stream_test m q (E k p u) (B k p D u) cc sc pm
  obtain ⟨J,jb⟩ := d.bound
  let A : ℝ≥0 := ⟨|M| + T*|N| + |J|,by positivity⟩
  have bd (t) (ht : t ∈ Icc 0 T) (z) : M+t*N + |eval χ t z| ≤ A := by
    exact add_le_add (add_le_add (le_abs_self M)
      (mul_le_mul ht.2 (le_abs_self N) (by linarith [a.safe.growth]) p))
      ((show |eval χ t z| ≤ J by simpa using jb t z).trans (le_abs_self J))
  obtain ⟨sq,hb⟩ := sharper r pd cc sc w j (fun t _ z => ((cut t).bounds z).1)
    (fun t _ => radw t) A bd
  let b := Entropy.quadratic A
  let U := fun t => b.lift (f t - d.density t)
  let Z := fun t => b.lift (residual a h δ f d.density l.density t)
  let X := fun t => moment φ t (U t)
  have sol := r.evolution.equation
  have cu : Continuous U := (b.lip.continuous_compLp b.zero).comp (sol.cont.sub d.density_cont)
  have cz : Continuous Z := (b.lip.continuous_compLp b.zero).comp
    (residual_cont r d.density_cont l.density_cont)
  have cx : Continuous X := y.continuous_moment cu
  have ex (t) (ht : t ∈ Icc 0 T) : X t = squareMass ψ f V t ∧
      Integrable (fun x => distSq (atPoint (f t) x) (V t) * ψ (t,x)) := by
    have k := distance_at (cut t) (e t) (v t ht)
      ((ov t ht).mono fun _ g l => g (mt mem_closedBall_zero_iff.mp
        (not_le.mpr (lr.trans_lt l)))) ((off t ht).mono fun _ g l => g (lr.trans_lt l)) (sq t ht)
    have j := y.weighted t (U t)
    exact ⟨(integral_prod _ j).trans (integral_congr_ae k),j.integral_prod_left.congr k⟩
  have xe : EqOn X (squareMass ψ f V) (Icc 0 T) := fun t ht => (ex t ht).1
  refine ⟨cx.continuousOn.congr xe.symm,fun t ht => (ex t ht).2,?_⟩
  rw [← xe (show T ∈ Icc 0 T from ⟨p,le_rfl⟩),← xe (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,p⟩),
    ← intervalIntegral.integral_congr (show EqOn X (squareMass ψ f V) (uIcc 0 T) by
      rwa [uIcc_of_le p])]
  obtain ⟨ie,ce⟩ := electric_integrals_sq (E k p u) c.continuous s
  have cw := (stream_test m q (E k p u) (B k p D u) w j pm).continuous_moment cu
  have ct := cx.add (y.continuous_moment cz)
  apply aggregate p cx ct cw ce
  · rw [add_assoc,← intervalIntegral.integral_add (ct.intervalIntegrable ..)
      (cw.intervalIntegrable ..)]
    exact hb
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have j := cost_at a h m pm (E k p u) (B k p D u) δ f cc sc cy rad cost
      (ode t ht) y (cut t) (e t) (v t ht') (ov t ht') lr (off t ht')
      (r.evolution.box t ht') (mv t ht') (ie t) A (sq t ht')
    rw [add_mul,one_mul,add_assoc]
    exact add_le_add le_rfl j
  intro t ht
  have nn : absolute (U t) = U t := by
    apply Lp.ext
    filter_upwards [absolute_ae (U t),sq t (Ioo_subset_Icc_self ht)] with y a b'
    change U t y = _ at b'
    exact a.trans (abs_of_nonneg (b'.symm ▸ sq_nonneg _))
  simpa only [nn] using stream_moment m q pm (E k p u) (B k p D u) c w j (fun i => eq i t)
    (bound t ht) (u:=U t) (by
      filter_upwards [off t (Ioo_subset_Icc_self ht),sq t (Ioo_subset_Icc_self ht)] with z g k u
      exact k.trans (by rw [g (lr.trans_lt u),oc t z u,sub_zero,zero_pow (by norm_num)]))
