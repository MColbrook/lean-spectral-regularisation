module

public import SpectralRegularisation.Implementation.PhaseWeightMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightPadCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPhaseWeightProgram
open NLAPhaseWeightCode NLAPhaseWeightLayout NLAPhaseWeightMetadata

def prepared (radix next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult radix next (run args {s with pc:=0})

theorem assignments_call (radix b next : ℕ) (args : List Assignment) (hb : b<9)
    (hBlock : block radix b=call radix b next (program args))
    (s : MachineState) (hp : s.pc=address radix b) :
    execute (weightProgram radix) (args.length+1) s=some (prepared radix next args s) := by
  obtain ⟨he,hh,hpf⟩:=program_correct args {s with pc:=0} rfl
  exact execute_call radix b next (program args) hb hBlock s (run args {s with pc:=0}) hp args.length he hh

theorem prepared_memory (radix next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared radix next args s).memory=s.memory := run_memory args {s with pc:=0}

theorem prepared_reals (radix next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared radix next args s).registers=s.registers := run_reals args {s with pc:=0}

theorem prepared_cache (radix next K source A B : ℕ) (args : List Assignment) (s : MachineState)
    (h : Cache radix K source A B s) (hSmall : ∀ a∈args,destination a<40000) :
    Cache radix K source A B (prepared radix next args s) := by
  apply cache_transfer radix K source A B (run args {s with pc:=0}) _
  · exact cache_run radix K source A B {s with pc:=0} args
      (cache_transfer radix K source A B s _ h (by intro i hi;rfl)) hSmall
  · intro i hi;rfl

theorem layout_call (radix K source A B : ℕ) (s : MachineState)
    (hp : s.pc=address radix 2) (hK : s.indices 40000=K) (hS : s.indices 40001=source)
    (hB : s.indices 40002=B) (hZero : s.indices 40003=0)
    (hA : s.indices 17=A) (hT : s.indices 16=taylorCount A) :
    let f:=prepared radix 3 (layoutAssignments radix) s
    execute (weightProgram radix) 22 s=some f ∧ f.pc=address radix 3 ∧
      Cache radix K source A B f ∧ f.memory=s.memory ∧ f.registers=s.registers ∧
      f.indices 0=padCount K A ∧ f.indices 1=K ∧ f.indices 16=source ∧ f.indices 17=gPad A B ∧
      (∀ i : ℕ, 40100 ≤ i → f.indices i=s.indices i) := by
  dsimp only
  have he:=assignments_call radix 2 3 (layoutAssignments radix) (by decide) rfl s hp
  obtain ⟨h0,h1,h16,h17⟩:=layout_arguments radix K source A B {s with pc:=0} hK hS hB hZero hA hT
  refine ⟨by simpa only [layoutAssignments_length] using he,rfl,?_,
    prepared_memory _ _ _ _,prepared_reals _ _ _ _,h0,h1,h16,h17,?_⟩
  · exact cache_transfer radix K source A B (run (layoutAssignments radix) {s with pc:=0}) _
      (layout_cache radix K source A B {s with pc:=0} hK hS hB hZero hA hT) (by intro i hi;rfl)
  · intro i hi;exact layout_index_frame radix {s with pc:=0} i hi

theorem padding_call (radix K source A B b next P m src dst : ℕ) (hb : b<9)
    (hBlock : block radix b=call radix b next NLAPolynomialPadCopy.padCopyProgram)
    (p : Polynomial ℂ) (hDegree : p.degree<(m:WithBot ℕ)) (hCount : m≤P)
    (hBefore : src+2*m≤dst) (s : MachineState) (hp : s.pc=address radix b)
    (hCache : Cache radix K source A B s)
    (hP : s.indices 0=P) (hM : s.indices 1=m) (hS : s.indices 16=src) (hD : s.indices 17=dst)
    (hWords : ∀ i : ℕ, i<m → NLAPolynomialDegree.readComplex s.memory src i=p.coeff i) :
    ∃ ticks f,execute (weightProgram radix) ticks s=some f ∧ f.pc=address radix next ∧
      ticks≤19*P+28 ∧ Cache radix K source A B f ∧
      (∀ i : ℕ, i<P → NLAPolynomialDegree.readComplex f.memory dst i=p.coeff i) ∧
      (∀ x : ℕ, x<dst ∨ dst+2*P≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 34 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 1 ≤ r → f.registers r=s.registers r) := by
  obtain ⟨t,u,he,hh,hpu,hout,ht⟩:=NLAPolynomialPadCopy.padCopyProgram_correct P m src dst p hCount
    (Or.inr (Or.inr hBefore)) {s with pc:=0} rfl hP hM hS hD hWords
  have hc:=execute_call radix b next NLAPolynomialPadCopy.padCopyProgram hb hBlock s u hp t he hh
  refine ⟨t+1,callResult radix next u,hc,rfl,by omega,?_,?_,hout.memory,hout.indices,hout.registers⟩
  · exact cache_transfer radix K source A B s _ hCache (by intro i hi;exact hout.indices i (by omega))
  · intro i hi
    have hw:=hout.coefficients i hi
    rw [NLANewtonReciprocal.truncate_eq_self m p hDegree] at hw
    exact hw

end NLAPhaseWeightPadCalls
