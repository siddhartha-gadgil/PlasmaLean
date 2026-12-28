/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedProbe
public import PlasmaLean.Design.CircularMovingGraphRelColumnTensorAngular

/-! # Signed kinetic law and angular integration by parts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Average (V)

abbrev Slots (E : Type) := Fin 6 → XP → E

/-- The difference equation in conservative form. G is the difference
of the two phase densities times their respective Lorentz forces. -/
def equation (m : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ)
    (F Q : Slots ℝ) (G : Slots Space) (φ : Weight) (i : Fin 6) (y : XP) :=
  fderiv ℝ (φ i) (unpack y) (F i y, F i y • V (m i) y.2,G i y) +
    F i y * test (lapWeight rate φ) i y + Q i y * test φ i y

def back (t : ℝ) (w : Ray) (x : Spacetime) := x.snd - (t-x.fst) • (w:Space)

/-- The part remaining after the transport and angular integrations by parts. -/
def residue (m : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ)
    (F Q : Slots ℝ) (G : Slots Space) (c : Retarded.Profile) (b : Symbol)
    (t : ℝ) (w : Ray) (i : Fin 6) (y : XP) :=
  let a := Retarded.normal m b i w
  F i y * (c i y.2 + a y.2 - kappa (tangent m b i y.2) w) -
    (t-y.1.fst) * (fderiv ℝ a y.2 (G i y) +
      F i y * (rate i ‖y.2‖ * AngleTest.lap a y.2) + Q i y * a y.2)

variable {m : Fin 6 → ℝ} {b : Symbol} {K : Space → ℝ}
    {t L : ℝ} {c : Retarded.Profile} {D : Set Space}

/-- Signed weak law on probes ending at the vertex time. The initial
term is zero because the launches agree. -/
def Balance (t L : ℝ) (D : Set Space) (m : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ)
    (F Q : Slots ℝ) (G : Slots Space) (b : Symbol) (K : Space → ℝ) : Prop :=
  ∀ w : Ray, let φ := rayTest K t w (Retarded.multiplier m b w)
    (∀ i, Integrable (equation m rate F Q G φ i) (sectionMeasure t D (closedBall 0 L))) ∧
    (∑ i, ∫ y, equation m rate F Q G φ i y ∂sectionMeasure t D (closedBall 0 L)) = 0

def divergenceTerm (m : Fin 6 → ℝ) (b : Symbol) (K : Space → ℝ)
    (t : ℝ) (w : Ray) (i : Fin 6) (y : XP) :=
  (t-y.1.fst) * fderiv ℝ K (back t w y.1) (tangent m b i y.2 w) +
    K (back t w y.1) * kappa (tangent m b i y.2) w

theorem cancel (pm : ∀ i, 0 < m i) (e : Smooth b) (ck : ContDiff ℝ 1 K)
    (t : ℝ) (i : Fin 6) (y : XP) :
    (∫ w : Ray, divergenceTerm m b K t w i y ∂sphereLaw) = 0 := by
  have c : Continuous (fun w : Ray => back t w y.1) := by unfold back; fun_prop
  have d := ((tangent_smooth pm e i).continuous.comp
    (continuous_const (y:=y.2) |>.prodMk (continuous_subtypeVal (p:=fun z => z ∈ sphere (0:Space) 1))))
  have a := (continuous_const (y:=t-y.1.fst)).mul
    (((ck.continuous_fderiv one_ne_zero).comp c).clm_apply d)
  have h := (ck.continuous.comp c).mul
    ((tangent_kappa pm e i).comp (continuous_const (y:=y.2) |>.prodMk continuous_id))
  unfold divergenceTerm
  erw [integral_add (a.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [Pi.mul_apply, Function.comp_apply,Function.uncurry,id_eq,back]
  rw [tangent_parts pm e ck,neg_add_cancel]


theorem decompose (pm : ∀ i, 0 < m i) (e : Smooth b) (ck : ContDiff ℝ 1 K)
    (rate : Fin 6 → ℝ → ℝ) (F Q : Slots ℝ) (G : Slots Space) (c : Retarded.Profile)
    (t : ℝ) (w : Ray) (i : Fin 6) (y : XP) :
    F i y * test (light K t w c b) i y -
      F i y * divergenceTerm m b K t w i y -
      equation m rate F Q G (rayTest K t w (Retarded.multiplier m b w)) i y =
    K (back t w y.1) * residue m rate F Q G c b t w i y := by
  let a := Retarded.multiplier m b w
  have eq :
      (F i y,F i y • V (m i) y.2,G i y) =
      F i y • ((1:ℝ),V (m i) y.2,(0:Space)) +
        (((1:ℝ),V (m i) y.2,G i y) - (1,V (m i) y.2,(0:Space))) := by
    ext <;> simp
  have ea := fun u => ray_deriv (a:=a) ck t w (normal_slot pm e w) i y.1.fst y.1.snd y.2 u
  unfold equation
  rw [eq,map_add,map_smul,map_sub]
  erw [ea,ea (V (m i) y.2)]
  simp only [test,Retarded.light,divergenceTerm,back,residue,lapWeight,rayTest,Column.lap_scale,a,
    Retarded.multiplier,map_zero]
  rw [Retarded.split m b i w y.2,map_add]
  simp only [smul_eq_mul]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
