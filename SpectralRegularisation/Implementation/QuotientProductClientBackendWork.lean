module

public import SpectralRegularisation.Implementation.QuotientProductBackendWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductClientBackend
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLARootProductRegisterCertificate
open NLAQuotientProductWrapperRuntime NLAQuotientProductBackend

theorem extended_backend (B : ℕ) (hB : 2048≤B) :
    NLANewtonStepMachine.ProductBackend compiledProgram (fun P=>B*P) clock := by
 constructor
 · exact product_backend.nonempty
 · intro before after stop P a b out p q s hpos hp hq hA hC hpc h0 h1 h15 h16 h17 h18 hwA hwB
   have hscratch : scratchWords P≤B*P := Nat.mul_le_mul_right P hB
   have hA' : a+2*P≤out ∨ out+4*P+scratchWords P≤a := by rcases hA with h|h <;> omega
   have hC' : b+2*P≤out ∨ out+4*P+scratchWords P≤b := by rcases hC with h|h <;> omega
   obtain ⟨ticks,f,he,hstop,hpf,hv,hm,hi,hr,hclock⟩:=
    product_backend.run before after stop P a b out p q s hpos hp hq hA' hC'
     hpc h0 h1 h15 h16 h17 h18 hwA hwB
   refine ⟨ticks,f,he,hstop,hpf,hv,?_,hi,hr,hclock⟩
   intro x hx
   apply hm
   omega

def rootProgram (_k : ℕ) : Program := compiledProgram
def scratchWords (k P : ℕ) : ℕ := 67*k*P
def rootClock (_k P : ℕ) : ℕ := clock P

theorem productBackend (k : ℕ) (hk : 32≤k) :
    NLANewtonStepMachine.ProductBackend (rootProgram k) (scratchWords k) (rootClock k) := by
 exact extended_backend (67*k) (by omega)

theorem clock_mono (P Q : ℕ) (hPQ : P≤Q) : clock P≤clock Q := by
 have hl:=Nat.clog_mono_right 2 hPQ
 unfold clock
 gcongr <;> omega

end NLAQuotientProductClientBackend
