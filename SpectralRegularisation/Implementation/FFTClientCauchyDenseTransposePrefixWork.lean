module

/- Attributed source port of CauchyDenseTransposePrefixWork; original pinned source SHA256 f83a6bdb6de71d87b1906e008b0eeef3a7a32bff9c884890f0fb558619b5898e. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseWordFrameWork
public import SpectralRegularisation.Implementation.CauchyDenseDomainWork

@[expose] public section

namespace NLAFFTClientCauchyDenseTransposePrefix
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAOrdinaryRectangularTransposeProgram NLAOrdinaryRectangularTransposeExecution
open NLACauchyDenseLayout NLACauchyDenseSetup NLAFFTClientCauchyDenseArguments
open NLAFFTClientCauchyDenseTransposeStages NLACauchyDenseStageExecution NLAFFTClientCauchyDenseWordFrame NLACauchyDenseDomain

def prefixProgram : Program := sequenceProgram (program setupAssignments)
 (sequenceProgram uTransposeProgram bTransposeProgram)

theorem setup_high (s : MachineState) (i : ℕ) (hi : 51000 ≤ i) :
 (run setupAssignments s).indices i=s.indices i := by
 apply run_index_outside
 intro a ha
 have hd : ∀ x∈setupAssignments,destination x<51000 := by simp [setupAssignments,destination]
 have h:=hd a ha
 omega

theorem prefixProgram_correct (n w r a b U V B output base : ℕ) (s : MachineState)
 (hp : s.pc=0) (h0 : s.indices 0=n) (h1 : s.indices 1=w) (h2 : s.indices 2=r)
 (ha : s.indices 15=a) (hb : s.indices 16=b) (hU : s.indices 17=U)
 (hV : s.indices 18=V) (hB : s.indices 19=B) (hout : s.indices 20=output)
 (hbase : s.indices 21=base) (hs : SourcesBefore n w r a b U V B output base) :
 ∃ ticks t,execute prefixProgram ticks s=some t ∧ Halted prefixProgram t ∧
 NLACauchyDenseSetup.Cached n w r a b U V B output base t ∧
 ticks ≤ 49+transposeClock n w+transposeClock n r ∧
 (∀ l,l<w → ∀ i,i<n → NLAPolynomialDegree.readComplex t.memory (uTranspose n w r base) (n*l+i)=
  NLAPolynomialDegree.readComplex s.memory U (w*i+l)) ∧
 (∀ j,j<r → ∀ i,i<n → NLAPolynomialDegree.readComplex t.memory (bTranspose n w r base) (n*j+i)=
  NLAPolynomialDegree.readComplex s.memory B (r*i+j)) ∧
 (∀ x,(x<uTranspose n w r base ∨ leftPolynomial n w r base ≤ x) → t.memory x=s.memory x) ∧
 (∀ i,51000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
 let m:=run setupAssignments s
 have cm:=setup_values n w r a b U V B output base s h0 h1 h2 ha hb hU hV hB hout hbase
 have cm0 : NLACauchyDenseSetup.Cached n w r a b U V B output base {m with pc:=0} :=
  cached_transfer n w r a b U V B output base m _ cm (fun _ _=>rfl)
 obtain ⟨tu,u,eu,hu,cu,ctu,wu,mu,iu,ru⟩:=uTransposeProgram_correct n w r a b U V B output base {m with pc:=0} rfl cm0 hs.U_end
 have cu0 : NLACauchyDenseSetup.Cached n w r a b U V B output base {u with pc:=0} :=
  cached_transfer n w r a b U V B output base u _ cu (fun _ _=>rfl)
 obtain ⟨tv,v,ev,hv,cv,ctv,wv,mv,iv,rv⟩:=bTransposeProgram_correct n w r a b U V B output base {u with pc:=0} rfl cu0 hs.B_end
 let pair:=relocateState uTransposeProgram.length v
 have epair:=execute_sequence uTransposeProgram bTransposeProgram {m with pc:=0} u v tu tv eu hu ev
 have hpair : Halted (sequenceProgram uTransposeProgram bTransposeProgram) pair:=halted_sequence _ _ v hv
 obtain ⟨em,hm,_⟩:=program_correct setupAssignments s hp
 let t:=relocateState (program setupAssignments).length pair
 have et:=execute_sequence (program setupAssignments) (sequenceProgram uTransposeProgram bTransposeProgram)
  s m pair 37 (tu+1+tv) (by simpa only [setup_length] using em) hm epair
 have ht : Halted prefixProgram t:=halted_sequence _ _ pair hpair
 have ct : NLACauchyDenseSetup.Cached n w r a b U V B output base t:=
  cached_transfer n w r a b U V B output base v t cv (fun _ _=>rfl)
 refine ⟨37+1+(tu+1+tv),t,et,ht,ct,?_,?_,?_,?_,?_,?_⟩
 · omega
 · intro l hl i hi
   have hprod:=Nat.mul_le_mul_left n (Nat.succ_le_iff.mpr hl)
   have hindex : n*l+i<n*w := by nlinarith
   have hspan : uTranspose n w r base+2*(n*w) ≤ bTranspose n w r base := by
    simp only [bTranspose,Nat.mul_assoc]
    omega
   have kept:=outside_word u.memory v.memory (uTranspose n w r base) (n*w)
    (bTranspose n w r base) (2*n*r) (n*l+i) mv (Or.inl hspan) hindex
   have orig:=wu l hl i hi
   simp only [gather_complexWord] at orig
   simpa only [t,pair,relocated_memory,m,run_memory] using kept.trans orig
 · intro j hj i hi
   have hprod:=Nat.mul_le_mul_left r (Nat.succ_le_iff.mpr hi)
   have hindex : r*i+j<n*r := by nlinarith
   have hlo:base ≤ uTranspose n w r base := (ordered n w r base).1
   have hspan : B+2*(n*r) ≤ uTranspose n w r base := by nlinarith [hs.B_end]
   have kept:=outside_word m.memory u.memory B (n*r) (uTranspose n w r base)
    (2*n*w) (r*i+j) mu (Or.inl hspan) hindex
   have val:=wv j hj i hi
   simp only [gather_complexWord] at val
   simpa only [t,pair,relocated_memory,m,run_memory] using val.trans kept
 · intro x hx
   have ho:=ordered n w r base
   have huX : x<uTranspose n w r base ∨ uTranspose n w r base+2*n*w ≤ x := by
    rcases hx with hx|hx
    · exact Or.inl hx
    · right;dsimp [leftPolynomial,bTranspose] at hx;omega
   have hvX : x<bTranspose n w r base ∨ bTranspose n w r base+2*n*r ≤ x := by
    rcases hx with hx|hx
    · left;have hle:=ho.2.1;omega
    · right;exact hx
   simpa only [t,pair,relocated_memory,m,run_memory] using (mv x hvX).trans (mu x huX)
 · intro i hi
   exact (iv i hi).trans ((iu i hi).trans (setup_high s i hi))
 · intro i hi
   simpa only [t,pair,relocated_reals,m,run_reals] using (rv i hi).trans (ru i hi)

end NLAFFTClientCauchyDenseTransposePrefix
