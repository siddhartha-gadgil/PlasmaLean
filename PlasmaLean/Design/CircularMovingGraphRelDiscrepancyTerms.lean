/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFiber

/-! # Exact shifted angular operator and Lorentz contributions in the Kato terms -/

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

/-- The field pair seen by translated particles at a single time. -/
def FieldsAt (c : Space) (t : ℝ) (D H : Flight.Field) (U : Spacetime → Values) : Prop :=
  ∀ᵐ x : Space, electric (U (WithLp.toLp 2 (t,x))) = D.val t (x+c) ∧
    magnetic (U (WithLp.toLp 2 (t,x))) = H.val t (x+c)

def advect (m q : Fin 6 → ℝ) (U : Spacetime → Values) (φ : Weight) (t : ℝ) : Profile :=
  fun i y => Transport.streaming m q φ t y.1 (U (WithLp.toLp 2 (t,y.1))) (i,y.2)

variable {c : Space} {t : ℝ} {U : Spacetime → Values} {H : Flight.Field}

theorem FieldsAt.stream_ae (e : FieldsAt c t D H U)
    (d : ∀ i, ContDiff ℝ 1 (φ i)) (m q : Fin 6 → ℝ) :
    ∀ᵐ x : Space, ∀ i p,
      eval (stream m q D H (offsetTest c φ)) t (x+c,i,p) =
        advect m q U φ t i (x,p) := by
  filter_upwards [e] with x h
  intro i p
  rw [eval,stream,translate_deriv d,advect,Transport.streaming,kick_eq]
  let Y := U (WithLp.toLp 2 (t,x))
  have a : readE Y.1 = D.val t (x+c) := h.1
  have b : readB Y.1 + Y.2 = H.val t (x+c) := h.2
  rw [a,b]
  rfl

theorem shifted_jump (rate : Fin 6 → ℝ → ℝ) (δ : ℝ) (φ : Weight)
    (t : ℝ) (c x : Space) (i : Fin 6) (p : Space) :
    eval (jumpWeight rate δ (offsetTest c φ)) t (x+c,i,p) =
      jumpWeight rate δ φ i (t,x,p) := by
  simp only [eval,jumpWeight,offsetTest,add_sub_cancel_right]

def defect (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (δ : ℝ)
    (U : Spacetime → Values) (χ : Weight) (t : ℝ) (Q : Profile) : Profile :=
  fun i y => Q i y + jumpWeight rate δ χ i (t,y) - advect m q U χ t i y

theorem FieldsAt.residual (w : FieldsAt c t D H U) (a : Source q T ρ M N P G)
    (h : ∀ i, Measurable (rate i)) (m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
    (δ : ℝ) (f : ℝ → Total) (d : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    {Q : Profile} (r : At c (reaction a f t) Q) :
    let o := offset_test c (φ:=χ) ⟨fun i => (d i).continuous,s⟩
    let l := (stream_test m q D H (offset_smooth c d) o.supp pm).density
    At c (Pulse.residual a h δ f o.density l t) (defect m q rate δ U χ t Q) := by
  intro o l
  have z := residual_ae a h m pm D H δ f (offset_smooth c d) o.supp t
  filter_upwards [shifted c z,w.stream_ae d m q,r] with x b g l
  intro i
  filter_upwards [b i,l i] with p u v
  rw [defect,u,shifted_jump,g,v]

def dual (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (δ : ℝ)
    (U : Spacetime → Values) (φ : Weight) (t : ℝ) : Profile :=
  fun i y => advect m q U φ t i y + jumpWeight rate δ φ i (t,y)

theorem FieldsAt.action (w : FieldsAt c t D H U)
    (h : ∀ i, Measurable (rate i)) (m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
    (q : Fin 6 → ℝ) (δ : ℝ) (d : ∀ i, ContDiff ℝ 1 (φ i)) (s : ∀ i, HasCompactSupport (φ i))
    {y : Total} {F : Profile} (r : At c y F) :
    moment (jumpWeight rate δ (offsetTest c φ)) t y +
      moment (stream m q D H (offsetTest c φ)) t y =
        total (fun i x => dual m q rate δ U φ t i x * F i x) := by
  have o := offset_test c (φ:=φ) ⟨fun i => (d i).continuous,s⟩
  have l := stream_test m q D H (offset_smooth c d) o.supp pm
  rw [moment,moment,← integral_add (jump_int o h δ t y) (l.weighted t y)]
  apply total_eq ((jump_int o h δ t y).add (l.weighted t y)) c
  filter_upwards [w.stream_ae d m q,r] with x a b
  intro i
  filter_upwards [b i] with p e
  simp only [Pi.add_apply,e,shifted_jump,a,dual]
  ring

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
