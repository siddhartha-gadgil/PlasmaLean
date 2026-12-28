/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupRayZero

/-! # Removing the homogeneous reference from retarded field observations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Mild.Pulse Pulse.Retarded MaxwellGroup.Kirchhoff
open Average (V V_smooth)

namespace Stability

namespace Supremum


variable {x₀ : Total} {T ρ P M N R J δ l B : ℝ}
    {G : ℝ → Cell → Cell} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {D H : Flight.Field} {a : Mild.Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {χ : Pulse.Weight} {Y : Pulse.Exterior.Profile} {V₀ : ℝ → Cell}
    {b : Space} {t : ℝ} {f g : ℝ → Total}

variable {A L I E K W U C : ℝ}

variable {F : Symbol} {c : Retarded.Profile} {κ : Space → ℝ}

variable {k : MaxwellGroup.Kernel} {p : 0 ≤ T}
    {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T}


theorem Window.light_moment (v : Window b J Y χ) (rad : Pulse.Exterior.Radial Y)
    (e : Smooth F) (cc : ∀ i, Continuous (c i)) (odd : ∀ i p, c i (-p) = -c i p)
    (i : Inside b J t κ) (ck : ContDiff ℝ 1 κ) (hk : HasCompactSupport κ)
    {s : ℝ} (hs : s ∈ Icc 0 t) (w : Ray) :
    Pulse.moment (Retarded.light κ t w c F) s (v.test.density s) = 0 := by
  obtain ⟨C,l,o⟩ := test_support v.test
  let φ := Retarded.light κ t w c F
  have d : Integrable (fun z => v.test.density s z * eval φ s z) ν :=
    moment_int ((light_family e cc ck t).fixed w) l (o s)
  have a : (fun z => v.test.density s z * eval φ s z) =ᵐ[ν]
      (fun z => eval χ s z * eval φ s z) := by
    filter_upwards [v.test.density_ae s] with z j
    rw [j]
  have g := d.congr a
  unfold Pulse.moment
  rw [integral_congr_ae a,integral_prod_symm _ g,integral_prod _ g.integral_prod_right,
    integral_count]
  apply Finset.sum_eq_zero
  intro n _
  let y := fun z : Space => ∫ x : Space, eval χ s (x,n,z) * eval φ s (x,n,z)
  have f (p : Space) : y p =
      Pulse.Exterior.value Y s (n,p) * ((∫ x, κ x) * c n p) :=
    v.light_slice i ck hk hs w (n,p)
  have j : (fun p => y (-p)) =ᵐ[volume] fun p => -y p := by
    filter_upwards with p
    rw [f,f,odd,show Pulse.Exterior.value Y s (n,-p) = Pulse.Exterior.value Y s (n,p)
      from rad n s _ _ (norm_neg _),mul_neg,mul_neg]
  have h := integral_congr_ae j
  rw [integral_neg,integral_neg_eq_self] at h
  change (∫ p, y p) = 0
  linarith only [h]

theorem Window.subtract (v : Window b J Y χ) (rad : Pulse.Exterior.Radial Y)
    (r : Mild.Pulse a h m pm k p D δ R x₀ u₀ u f)
    (e : Smooth F) (cc : ∀ i, Continuous (c i)) (odd : ∀ i p, c i (-p) = -c i p)
    (i : Inside b J t κ) (ck : ContDiff ℝ 1 κ) (hk : HasCompactSupport κ)
    (ht : t ≤ T) {s : ℝ} (hs : s ∈ Icc 0 t) (w : Ray) :
    Pulse.moment (Retarded.light κ t w c F) s (f s-v.test.density s) =
      Pulse.moment (Retarded.light κ t w c F) s (f s) := by
  obtain ⟨C,l,o⟩ := test_support v.test
  obtain ⟨X,l₁,o₁⟩ := r.support
  have d := moment_int ((light_family e cc ck t).fixed w) l (o s)
  have j := moment_int ((light_family e cc ck t).fixed w) l₁
    ((o₁ s ⟨hs.1,hs.2.trans ht⟩).mono fun _ u h => (u h).1)
  nth_rw 1 [← sub_zero (Pulse.moment (Retarded.light κ t w c F) s (f s)),
    ← v.light_moment rad e cc odd i ck hk hs w]
  unfold Pulse.moment
  rw [← integral_sub j d]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (f s) (v.test.density s)] with z h
  rw [h,Pi.sub_apply,sub_mul]

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
