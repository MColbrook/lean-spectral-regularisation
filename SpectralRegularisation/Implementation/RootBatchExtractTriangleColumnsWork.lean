module

public import SpectralRegularisation.Implementation.StridedRowCopyExecutionWork
public import SpectralRegularisation.Implementation.RootBatchDirectoryContributionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLAStridedRowCopyProgram NLAStridedRowCopyExecution

def triangleCopyArgs : List Assignment := [.literal 132698 0,.literal 132699 2,
  .add 0 133021 132698,.add 1 133022 132698,.add 2 133020 132698,.add 3 133022 132698,
  .mul 132697 132699 133024,.add 15 133023 132697,.add 133025 31 132697,.add 16 133025 132698,
  .mul 133026 133021 133022]
def extractTriangle :=sequenceProgram (program triangleCopyArgs) rowCopyProgram

/-- Copy the first d rows and a consecutive occupied group of columns
of the full ordinary triangular matrix. The small prefix of the fresh
destination guarantees the conservative disjoint-span contract of the
existing strided writer even for the last group. -/
theorem extract_triangle_columns (a : MachineState) (pc : a.pc=0) (n d m start base : ℕ)
    (N : a.indices 133020=n) (D : a.indices 133021=d) (M : a.indices 133022=m)
    (S : a.indices 133024=start) (A : a.indices 133023=base) (rows : d≤n) (width : start+m≤n)
    (live : base+2*(n*n)≤a.indices 31) :
    ∃ t f,execute extractTriangle t a=some f ∧ Halted extractTriangle f ∧ t≤d*(12*m+16)+37 ∧
      f.indices 133025=a.indices 31+2*start ∧ f.indices 133026=d*m ∧
      (∀ i<d,∀ j<m,NLAPolynomialDegree.readComplex f.memory (f.indices 133025) (i*m+j)=
        NLAPolynomialDegree.readComplex a.memory base (i*n+start+j)) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀ k,133030≤k → f.indices k=a.indices k) :=by
  obtain ⟨pre,hp,_⟩:=NLANaturalIndexCode.program_correct triangleCopyArgs a pc
  let c:={run triangleCopyArgs a with pc:=0}
  let out:=a.indices 31+2*start
  have cfg : c.indices 0=d ∧ c.indices 1=m ∧ c.indices 2=n ∧ c.indices 3=m ∧
      c.indices 15=base+2*start ∧ c.indices 16=out ∧ c.indices 133025=out ∧ c.indices 133026=d*m:=by
    simp [c,out,triangleCopyArgs,run,applyAssignment,destination,value,N,D,M,S,A]
  obtain ⟨d0,m1,n2,m3,src,dst,saved,size⟩:=cfg
  have sep : base+2*start+d*(2*n)≤out:=by
    have dn:=Nat.mul_le_mul_right n rows
    have rings : d*(2*n)=2*(d*n):=by ring
    unfold out;omega
  obtain ⟨t,f,go,hh,_,time,copy,_,_,_,_,old,high,_⟩:=rowCopyProgram_correct d m n m (base+2*start) out c rfl d0 m1 n2 m3 src dst
    (by omega) le_rfl (Or.inl sep)
  have loc : f.indices 133025=out:=(high _ (by decide)).trans saved
  have mem : c.memory=a.memory:=run_memory _ _
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre hp go,halted_sequence _ _ _ hh,by change 11+1+t≤_;omega,
    loc,(high _ (by decide)).trans size,?_,?_,?_⟩
  · intro i hi j hj;change NLAPolynomialDegree.readComplex f.memory (f.indices 133025) _=_
    rw [loc];apply Complex.ext
    · change f.memory (out+2*(i*m+j))=a.memory (base+2*(i*n+start+j))
      have word:=copy i hi (2*j) (by omega)
      rw [mem] at word
      convert word using 1 <;> congr 1 <;> ring
    · change f.memory (out+2*(i*m+j)+1)=a.memory (base+2*(i*n+start+j)+1)
      have word:=copy i hi (2*j+1) (by omega)
      rw [mem] at word
      convert word using 1 <;> congr 1 <;> ring
  · intro x hx;exact (old x (Or.inl (by unfold out;omega))).trans (congrFun mem x)
  · intro k hk
    have before : c.indices k=a.indices k:=by
      simp [c,triangleCopyArgs,run,applyAssignment,destination,value,Function.update_of_ne (show k≠0 by omega),
        Function.update_of_ne (show k≠1 by omega),Function.update_of_ne (show k≠2 by omega),Function.update_of_ne (show k≠3 by omega),
        Function.update_of_ne (show k≠15 by omega),Function.update_of_ne (show k≠16 by omega),Function.update_of_ne (show k≠132697 by omega),
        Function.update_of_ne (show k≠132698 by omega),Function.update_of_ne (show k≠132699 by omega),
        Function.update_of_ne (show k≠133025 by omega),Function.update_of_ne (show k≠133026 by omega)]
    exact (high k (by omega)).trans before
end NLARootBatch.Packed
end
