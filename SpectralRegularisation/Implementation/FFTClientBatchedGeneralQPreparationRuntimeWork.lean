module

/- Attributed logarithmic adaptation of BatchedGeneralQPreparationRuntimeWork.lean; original
source SHA256 e616e30b6322db7e9fad8266d829cc25e12ccb4e1c0e78674cfafe74b8ac1982. Uses the
checked quotient-FFT clocks, retaining coefficient logarithms and a literal linear
coefficient count. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQPreparationExecutionWork
public import SpectralRegularisation.Implementation.FFTClientBatchedScalarColumnProductRuntimeWork
public import SpectralRegularisation.Implementation.FFTClientBatchedMonicReciprocalRuntimeWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQPreparationRuntime
open NLAFFTClientBatchedGeneralQPreparationData NLAFFTClientBatchedGeneralQPreparationExecution NLAFFTClientScalarLogBounds

theorem preparation_clock_bound (q R : ℕ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ)<(q:ℝ)^(119/50:ℝ)) :
    ∃ C : ℝ,0<C ∧ ∀ K n width base : ℕ,
      (preparationClock K q R n width base:ℝ) ≤ C*(width+1:ℕ)*
        (logSize (n+2):ℝ)^5*(n+2:ℕ) := by
  obtain ⟨C,hC,hProduct⟩:=NLAFFTClientBatchedScalarColumnProductRuntime.clock_bound_one_side q R hq hRank hGap
  let Cm : ℝ:=(NLAFFTClientBatchedMonicReciprocalRuntime.clockConstant:ℕ)
  have hCm : 0<Cm:=by dsimp only [Cm]; exact_mod_cast NLAFFTClientBatchedMonicReciprocalRuntime.clockConstant_positive
  refine ⟨2*C+Cm+60,by positivity,?_⟩
  intro K n width base
  let S : ℕ:=n+2
  let W : ℝ:=(width+1:ℕ)
  let F : ℝ:=(logSize S:ℝ)^5
  let V : ℝ:=(S:ℝ)
  have hW : 1≤W:=by dsimp only [W];exact_mod_cast (show 1≤width+1 by omega)
  have hJ : 1≤logSize S := (by decide : 1≤8).trans (logSize_ge S)
  have hF : 1≤F := by
    have hh := Nat.pow_le_pow_left hJ 5
    simp only [one_pow] at hh
    dsimp only [F]
    exact_mod_cast hh
  have hSV : (S:ℝ)≤V:=le_rfl
  have hProd:=hProduct K (productLayout n width base) (by change n-1≤2*n+1;omega) (Or.inr (by change (1:ℕ)≤1;decide))
  have hProd' : (NLAFFTClientBatchedScalarColumnProductExecution.clock K q R (productLayout n width base):ℝ)≤
      2*C*W*F*V := by
    have hWidth : (width+2:ℕ)≤(2:ℝ)*W:=by dsimp only [W];push_cast;linarith
    have hh : (NLAFFTClientBatchedScalarColumnProductExecution.clock K q R (productLayout n width base):ℝ)≤
        C*(width+2:ℕ)*F*V:=by simpa [productLayout,Nat.add_assoc,F,V,S] using hProd
    exact hh.trans (by calc
      _≤C*(2*W)*F*V:=by gcongr
      _= _ := by ring)
  have hMonicNat := NLAFFTClientBatchedMonicReciprocalRuntime.monic_clock_bound K n
  have hMonicReal : (NLAFFTClientBatchedMonicReciprocalExecution.monicClock K n:ℝ) ≤
      Cm*(S:ℝ)*(logSize S:ℝ)^4 := by
    dsimp only [Cm,S]
    exact_mod_cast hMonicNat
  have hJReal : (1:ℝ) ≤ logSize S := by exact_mod_cast hJ
  have h45 : (logSize S:ℝ)^4 ≤ (logSize S:ℝ)^5 := by
    exact pow_le_pow_right₀ hJReal (by decide)
  have hMonic : (NLAFFTClientBatchedMonicReciprocalExecution.monicClock K n:ℝ) ≤ Cm*W*F*V := by
    apply hMonicReal.trans
    change Cm*(S:ℝ)*(logSize S:ℝ)^4 ≤ Cm*W*(logSize S:ℝ)^5*(S:ℝ)
    calc
      _ ≤ Cm*(S:ℝ)*(logSize S:ℝ)^5 := by gcongr
      _ = Cm*1*(logSize S:ℝ)^5*(S:ℝ) := by ring
      _ ≤ _ := by gcongr
  have hLinearNat : width*(11*n+17)+19*n+96≤60*(width+1)*S := by
    have hA : width*(11*n+17)≤11*width*S:=by dsimp only [S];nlinarith only [Nat.zero_le width]
    have hB : 19*n+96≤48*S:=by dsimp only [S];omega
    nlinarith only [hA,hB,Nat.zero_le (width*S),Nat.zero_le S]
  have hLinear : ((width*(11*n+17)+19*n+96:ℕ):ℝ)≤60*W*F*V := by
    have h : ((width*(11*n+17)+19*n+96:ℕ):ℝ)≤60*W*(S:ℝ):=by dsimp only [W];exact_mod_cast hLinearNat
    apply h.trans
    calc
      _≤60*W*V:=by gcongr
      _=60*W*1*V:=by ring
      _≤60*W*F*V:=by gcongr
  have hEq : (preparationClock K q R n width base:ℝ)=
      (NLAFFTClientBatchedMonicReciprocalExecution.monicClock K n:ℝ)+
        (NLAFFTClientBatchedScalarColumnProductExecution.clock K q R (productLayout n width base):ℝ)+
          ((width*(11*n+17)+19*n+96:ℕ):ℝ) := by
    simp only [preparationClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  change _≤(2*C+Cm+60)*W*F*V
  rw [hEq]
  nlinarith only [hProd',hMonic,hLinear]

end NLAFFTClientBatchedGeneralQPreparationRuntime
