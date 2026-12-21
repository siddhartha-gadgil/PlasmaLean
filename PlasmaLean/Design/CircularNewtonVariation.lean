/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs


/-! # Pointwise Newton variations of the pressure equation and the winding defect -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

/-- Values and first derivatives at a fixed complex angle pair. The entries
`Ju` and `Wua` represent the mixed derivatives when J = X_a and W_a = P J. -/
structure JetData where
  X : ℂ
  Xu : ℂ
  J : ℂ
  Ja : ℂ
  Ju : ℂ
  P : ℂ
  Pa : ℂ
  Pu : ℂ
  Wu : ℂ
  Wua : ℂ
  H : ℂ
  Hx : ℂ
  Hp : ℂ
  Hpx : ℂ
  Hpp : ℂ
  freq : ℂ

structure Step where
  ξ : ℂ
  ξa : ℂ
  ξu : ℂ
  va : ℂ
  vu : ℂ
  β : ℂ
  κ : ℂ

open Filter Topology

/-- In commuting directions a and u, differentiating W_a = P J gives
the compatibility term used by the energy variation. -/
theorem mixed_derivative {W P J : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (a u : ℂ × ℂ)
    (hw : ContDiffAt ℂ 2 W x) (hp : DifferentiableAt ℂ P x)
    (hj : DifferentiableAt ℂ J x)
    (e : ∀ᶠ y in 𝓝 x, fderiv ℂ W y a = P y * J y) :
    fderiv ℂ (fun y => fderiv ℂ W y u) x a =
      fderiv ℂ P x u * J x + P x * fderiv ℂ J x u := by
  have d := ((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have ev (v w : ℂ × ℂ) :
      fderiv ℂ (fun y => fderiv ℂ W y v) x w = fderiv ℂ (fderiv ℂ W) x w v := by
    let L := ContinuousLinearMap.apply ℂ ℂ v
    change fderiv ℂ (L ∘ fderiv ℂ W) x w = _
    rw [(L.hasFDerivAt.comp x d).fderiv]
    rfl
  have sym := hw.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  have h : (fun y => fderiv ℂ W y a) =ᶠ[𝓝 x] P * J := e
  rw [ev,sym.eq,← ev,h.fderiv_eq,fderiv_mul hp hj]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

namespace JetData
variable (j : JetData) (s : Step)

def E := j.Wu - j.P*j.Xu + j.H
def R := j.Hp - (j.Xu + j.freq*j.J)
def Ea := j.Wua - j.Pa*j.Xu - j.P*j.Ju + j.Hx*j.J + j.Hp*j.Pa
def Ra := j.Hpx*j.J + j.Hpp*j.Pa - (j.Ju + j.freq*j.Ja)

def dX := j.J*s.ξ
def dJ := j.Ja*s.ξ + j.J*s.ξa
def dXu := j.Ju*s.ξ + j.J*s.ξu
def dWa := j.Pa*j.dX s + j.P*j.dJ s + s.va + s.β
def dWu := j.Pu*j.dX s + j.P*j.dXu s + s.vu + s.κ
def dP := j.Pa*s.ξ + (s.va+s.β)/j.J
def dE := j.dWu s - (j.dP s * j.Xu + j.P*j.dXu s) + (j.Hx*j.dX s + j.Hp*j.dP s)
def dR := j.Hpx*j.dX s + j.Hpp*j.dP s - (j.dXu s + j.freq*j.dJ s)

/-- Straight-line variation of the numerator and denominator of P. -/
def momentum (z : ℂ) := (j.P*j.J + z*j.dWa s) / (j.J + z*j.dJ s)
def phase (z : ℂ) := (j.X + z*j.dX s, j.momentum s z)

theorem momentum_deriv (h : j.J ≠ 0) : HasDerivAt (j.momentum s) (j.dP s) 0 := by
  have d := (((hasDerivAt_id' (0 : ℂ)).mul_const (j.dWa s)).const_add (j.P*j.J)).fun_div
    (((hasDerivAt_id' (0 : ℂ)).mul_const (j.dJ s)).const_add j.J) (by simpa)
  simp only [one_mul,zero_mul,add_zero] at d
  have e : (j.dWa s * j.J - j.P*j.J*j.dJ s) / j.J^2 = j.dP s := by
    unfold dWa dP dX
    field_simp
    ring
  rw [e] at d
  exact d

theorem phase_deriv (h : j.J ≠ 0) :
    HasDerivAt (j.phase s) (j.dX s,j.dP s) 0 := by
  unfold phase
  simpa only [one_mul] using
    (((hasDerivAt_id' (0 : ℂ)).mul_const (j.dX s)).const_add j.X).prodMk (j.momentum_deriv s h)

def gradient (a b : ℂ) : ℂ × ℂ →L[ℂ] ℂ :=
  a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ

/-- Actual complex first variations along the affine step for a Hamiltonian
and its momentum derivative, with the remaining parameters held fixed. -/
theorem error_derivatives (h : j.J ≠ 0) {H Hp : ℂ × ℂ → ℂ}
    (hH : HasFDerivAt H (gradient j.Hx j.Hp) (j.X,j.P))
    (hp : HasFDerivAt Hp (gradient j.Hpx j.Hpp) (j.X,j.P)) :
    HasDerivAt (fun z => j.Wu + z*j.dWu s - j.momentum s z * (j.Xu + z*j.dXu s)
        + H (j.phase s z)) (j.dE s) 0 ∧
    HasDerivAt (fun z => Hp (j.phase s z) -
        (j.Xu + z*j.dXu s + j.freq*(j.J + z*j.dJ s))) (j.dR s) 0 := by
  have p0 : j.momentum s 0 = j.P := by simp [momentum,h]
  have q0 : j.phase s 0 = (j.X,j.P) := by simp [phase,p0]
  rw [← q0] at hH hp
  have line (a b : ℂ) : HasDerivAt (fun z => a + z*b) b 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const b).const_add a
  have d := (j.momentum_deriv s h).fun_mul (line j.Xu (j.dXu s))
  simp only [p0,zero_mul,add_zero] at d
  exact ⟨((line j.Wu (j.dWu s)).fun_sub d).fun_add
          (hH.comp_hasDerivAt 0 (j.phase_deriv s h)),
    (hp.comp_hasDerivAt 0 (j.phase_deriv s h)).fun_sub
      ((line j.Xu (j.dXu s)).fun_add ((line j.J (j.dJ s)).const_mul j.freq))⟩

theorem energy_variation (h : j.J ≠ 0) (mix : j.Wua = j.Pu*j.J + j.P*j.Ju) :
    j.dE s = j.Ea*s.ξ + (s.vu + j.freq*s.va) + s.κ + j.freq*s.β +
      j.R*(s.va+s.β)/j.J := by
  unfold dE Ea R dP dWu dX
  rw [mix]
  field_simp
  ring

theorem winding_variation :
    j.dR s = j.Ra*s.ξ + j.Hpp*(s.va+s.β)/j.J - j.J*(s.ξu + j.freq*s.ξa) := by
  unfold dR Ra dP dX dXu dJ
  ring

/-- The uncancelled terms after solving the two cohomological equations.
No inversion or estimate of the Taylor remainder is assumed here. -/
theorem linear_residual (h : j.J ≠ 0) (mix : j.Wua = j.Pu*j.J + j.P*j.Ju)
    (mean : ℂ) (v : s.vu + j.freq*s.va = -j.E + mean)
    (κ : s.κ = -mean - j.freq*s.β)
    (ξ : s.ξu + j.freq*s.ξa = j.R / j.J + j.Hpp * (s.va+s.β) / j.J^2) :
    j.E + j.dE s = j.Ea*s.ξ + j.R*(s.va+s.β)/j.J ∧
    j.R + j.dR s = j.Ra*s.ξ := by
  constructor
  · rw [j.energy_variation s h mix,v,κ]
    ring
  · rw [j.winding_variation s,ξ]
    field_simp
    ring

end JetData
end PlasmaLean.Circular.CoilControl.Newton
