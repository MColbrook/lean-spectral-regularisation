module

public import SpectralRegularisation.Implementation.PhaseMultipointGridWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseMultipointEvaluation
open DeterministicSpectralRegularisation
open NLAPhaseMultipointProgram NLAPhaseMultipointMetadata NLAPhaseMultipointCode NLAPhaseMultipointGrid

def evaluationEnd (k N B : ℕ) : ℕ :=
  let d:=Nat.clog 2 (sampleCount N)
  let P:=2^d
  let tree:=NLAPolynomialMultipointLayout.treeEnd (evaluationArena N B) (67*k+4) d
  NLAPolynomialMultipointLayout.workspaceEnd k (NLAPolynomialMultipointLayout.workspace tree P d) N P

theorem multipoint_call (k N psrc B : ℕ) (hk : 2≤k) (radius : ℝ) (p : Polynomial ℂ)
    (hpDegree : p.degree<(N:WithBot ℕ)) (hPBefore : psrc+2*N≤B)
    (s : MachineState) (hp : s.pc=address k 5) (hCache : Cache N psrc B s)
    (hN : s.indices 0=N) (hCount : s.indices 1=sampleCount N)
    (hP : s.indices 15=psrc) (hSource : s.indices 16=B) (hArena : s.indices 17=evaluationArena N B)
    (hPWords : ∀ i : ℕ, i<N → NLAPolynomialDegree.readComplex s.memory psrc i=p.coeff i)
    (hPoints : ∀ i : ℕ, i<sampleCount N → NLAPolynomialDegree.readComplex s.memory B i=
      NLACayleyGridMachine.flatSample (mesh N) radius i) :
    ∃ ticks f,execute (phaseProgram k) ticks s=some f ∧ f.pc=address k 6 ∧
      ticks≤NLAPolynomialMultipointExecution.multipointClock k N (sampleCount N)+1 ∧
      Cache N psrc B f ∧
      (∀ i : ℕ, i<sampleCount N → NLAPolynomialDegree.readComplex f.memory (f.indices 2636) i=
        p.eval (NLACayleyGridMachine.flatSample (mesh N) radius i)) ∧
      (∀ i : ℕ, i<N → NLAPolynomialDegree.readComplex f.memory psrc i=p.coeff i) ∧
      (∀ i : ℕ, i<sampleCount N → NLAPolynomialDegree.readComplex f.memory B i=
        NLACayleyGridMachine.flatSample (mesh N) radius i) ∧
      (∀ z : ℕ, z<evaluationArena N B ∨ evaluationEnd k N B≤z → f.memory z=s.memory z) ∧
      (∀ i : ℕ, 38100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 32 ≤ r → f.registers r=s.registers r) := by
  have hPCoeffs : psrc+2*N≤evaluationArena N B := by unfold evaluationArena;omega
  have hNodes : B+2*sampleCount N≤evaluationArena N B := by unfold evaluationArena;exact le_rfl
  obtain ⟨t,u,he,hs,hpc,ht,hpad,hpadEq,hdepth,h2634,h2633,hout,hvalues,hcoeffs,hpoints,hmem,hi,hr⟩:=
    NLAPolynomialMultipoint.multipointProgram_in_caller (beforeBlocks k 5) (afterBlocks k 5)
      (.copy 0 0 (address k 6)) k N (sampleCount N) psrc B (evaluationArena N B) hk p
      (NLACayleyGridMachine.flatSample (mesh N) radius) hpDegree hPCoeffs hNodes s
      (by simpa only [beforeBlocks_length k 5 (by decide)] using hp) hN hCount hP hSource hArena hPWords hPoints
  rw [←program_at_call k 5 6 (NLAPolynomialMultipointProgram.rootProgram k) (by decide) rfl] at he hs
  refine ⟨t+1,callResult k 6 u,?_,rfl,by omega,?_,hvalues,hcoeffs,hpoints,hmem,?_,hr⟩
  · rw [execute_add,he,Option.bind_some]
    exact copy_jump k 6 u hs
  · exact cache_transfer N psrc B s _ hCache (by intro i hn;apply hi;omega)
  · intro i hn;exact hi i (by omega)

theorem read_complex_parts (memory : ℕ → ℝ) (base i : ℕ) (z : ℂ)
    (h : NLAPolynomialDegree.readComplex memory base i=z) :
    memory (base+2*i)=z.re ∧ memory (base+2*i+1)=z.im := by
  constructor
  · simpa [NLAPolynomialDegree.readComplex] using congrArg Complex.re h
  · simpa [NLAPolynomialDegree.readComplex] using congrArg Complex.im h

end NLAPhaseMultipointEvaluation
