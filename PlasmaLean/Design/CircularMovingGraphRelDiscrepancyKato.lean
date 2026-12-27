/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyEnd

/-! # Local absolute comparison for actual flights against nonradial translated tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Comparison

open Sample Transport

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {φ χ : Weight}

variable {A : ℝ} {c : Space} {F₀ : Profile} {F Q : Fin 6 → Spacetime → Space → ℝ}
    {U : Spacetime → Values}

def launch (φ χ : Weight) (F₀ : Profile) :=
  total (fun i y => |F₀ i y - χ i (0,y)| * φ i (0,y))

def errors (A : ℝ) (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (δ : ℝ)
    (U : Spacetime → Values) (Q : Fin 6 → Spacetime → Space → ℝ) (φ χ : Weight) :=
  ∫ t in Ioc 0 A, total (fun i y =>
    |defect m q rate δ U χ t (read Q t) i y| * φ i (t,y))

def pairing (A : ℝ) (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (δ : ℝ)
    (U : Spacetime → Values) (F : Fin 6 → Spacetime → Space → ℝ) (φ χ : Weight) :=
  ∫ t in Ioc 0 A, total (fun i y =>
    dual m q rate δ U φ t i y * |read F t i y - χ i (t,y)|)

theorem paired {Y : ℝ → Total} (cy : Continuous Y) (w : Probe A φ)
    (l : A ≤ T) (pa : 0 ≤ A) (h : ∀ i, Measurable (rate i)) (δ : ℝ)
    (m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (D H : Flight.Field)
    (field : ∀ᵐ t ∂volume.restrict (Ioc 0 A), FieldsAt c t D H U)
    (phase : ∀ᵐ t ∂volume.restrict (Ioc 0 A),
      At c (Y t) (fun i y => |read F t i y - χ i (t,y)|)) :
    (∫ t in (0:ℝ)..T, moment (jumpWeight rate δ (offsetTest c φ)) t (Y t)) +
      (∫ t in (0:ℝ)..T, moment (stream m q D H (offsetTest c φ)) t (Y t)) =
        pairing A m q rate δ U F φ χ := by
  have o := offset_test c w.test
  have j : Continuous (fun t => moment (jumpWeight rate δ (offsetTest c φ)) t (Y t)) := by
    simp_rw [← o.jump_moment h]
    exact o.continuous_moment (((multi h δ).generator 1 δ).continuous.comp cy)
  have k := (stream_test m q D H (offset_smooth c w.first) o.supp pm).continuous_moment cy
  rw [← intervalIntegral.integral_add (j.intervalIntegrable ..) (k.intervalIntegrable ..)]
  apply cut l pa
  · filter_upwards [field,phase] with t a b
    exact a.action h m pm q δ w.first w.compact b
  intro t b
  rw [w.end_jump c rate δ t b.le,w.end_stream c m q D H t b,add_zero]

/-- The duration of the approximant can exceed the test interval.
Finite jumps act on the comparison profile and on the weight. The source
is the signed spatial operator with the auxiliary shift subtracted. -/
theorem kato (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (pd : 0 < δ) (l : A ≤ T) (pa : 0 ≤ A) (w : Probe A φ)
    (d : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    (initial : At c (f 0) F₀)
    (phase : ∀ᵐ t ∂volume.restrict (Ioc 0 A), At c (f t) (read F t))
    (source : ∀ᵐ t ∂volume.restrict (Ioc 0 A), At c (reaction a f t) (read Q t))
    (field : ∀ᵐ t ∂volume.restrict (Ioc 0 A),
      FieldsAt c t (E k p u) (B k p D u) U) :
    0 ≤ launch φ χ F₀ + errors A m q rate δ U Q φ χ + pairing A m q rate δ U F φ χ := by
  have o := offset_test c (φ:=χ) ⟨fun i => (d i).continuous,s⟩
  have v := offset_test c w.test
  let D₁ := E k p u
  let D₂ := B k p D u
  let L := (stream_test m q D₁ D₂ (offset_smooth c d) o.supp pm).density
  let Y := fun t => absolute (f t - o.density t)
  let Z := fun t => absolute (residual a h δ f o.density L t)
  have cy : Continuous Y :=
    absolute_cont.comp (r.evolution.equation.cont.sub o.density_cont)
  have onset : moment (offsetTest c φ) 0 (Y 0) = launch φ χ F₀ :=
    (initial.diff (at_density o 0)).modulus.moment_eq 0 w.test
  have z : (∫ t in (0:ℝ)..T, moment (offsetTest c φ) t (Z t)) =
      errors A m q rate δ U Q φ χ := by
    apply cut l pa
    · filter_upwards [source,field] with t x y
      exact (y.residual a h m pm δ f d s x).modulus.moment_eq t w.test
    exact fun t b => w.end_moment c t b.le _
  have e := paired (F:=F) (χ:=χ) cy w l pa h δ m pm q D₁ D₂ field
    (phase.mono fun t b => (b.diff (at_density o t)).modulus)
  rw [← onset,← z,← e,← add_assoc]
  apply (w.end_moment c T l (Y T)).symm.le.trans
  exact r.kato_general pd (offset_smooth c d) o.supp
    (offset_smooth c w.first) v.supp (fun t h y => w.pos t h.1 _ _)

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
