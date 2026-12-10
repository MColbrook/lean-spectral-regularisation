module


public import SpectralRegularisation.Implementation.RootAssemblyRetainedPreparedWork
public import SpectralRegularisation.Implementation.RootAssemblyStridedFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyRetainedGather
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLAStridedRowCopyProgram NLAStridedRowCopyData NLARootAssemblyStridedFrame
  NLARootSeedPhysicalGramVector NLARootAssemblyCoordinateWrite

/-- Scan counter, count of already retained columns, matrix dimension, original base and
destination base are read from private registers that the strided copier preserves. -/
def arguments : List Assignment := [
  .literal 149920 0,.literal 149921 2,.add 0 150010 149920,.literal 1 1,
  .add 2 150010 149920,.add 3 150010 149920,.mul 15 150014 149921,.add 15 15 150011,
  .mul 16 150015 149921,.add 16 16 150012]
def gatherProgram : Program := sequenceProgram (program arguments) rowCopyProgram

structure CopyResult (n x dest : ℕ) (k j : Fin n) (s o : MachineState) : Prop where
  copied : matrixColumn n dest o.memory j=matrixColumn n x s.memory k
  other : ∀ i : Fin n,i≠j → matrixColumn n dest o.memory i=matrixColumn n dest s.memory i
  memory : ∀ a,a<dest ∨ dest+2*(n*n)≤a → o.memory a=s.memory a
  indices : ∀ i : ℕ, 150000 ≤ i → o.indices i=s.indices i
  reals : ∀ i : ℕ, 200 ≤ i → o.registers i=s.registers i

theorem fetch (n x dest : ℕ) (k j : Fin n) (s : MachineState) (pc : s.pc=0)
    (hn : s.indices 150010=n) (hx : s.indices 150011=x) (hd : s.indices 150012=dest)
    (hk : s.indices 150014=k.val) (hj : s.indices 150015=j.val)
    (sep : x+2*n+2*(n*n)≤dest) :
    ∃ t o,execute gatherProgram t s=some o ∧ Halted gatherProgram o ∧ t≤28*n+36 ∧
      CopyResult n x dest k j s o := by
  let m:=run arguments s
  have em:=program_correct arguments s pc
  have sm : m.memory=s.memory := run_memory arguments s
  have args : m.indices 0=n ∧ m.indices 1=1 ∧ m.indices 2=n ∧ m.indices 3=n ∧
      m.indices 15=x+2*k.val ∧ m.indices 16=dest+2*j.val := by
    simp [m,arguments,run,applyAssignment,destination,value,hn,hx,hd,hk,hj,Nat.mul_comm,Nat.add_comm]
  have hi (i : ℕ) (h : 150000 ≤ i) := execute_keeps_index (program arguments) i _ _ _ (programIndexWritesBelow_keeps _ 150000 _ (by unfold programIndexWritesBelow;decide) h) em.1
  have hre := run_reals arguments s
  have width : 1≤n := by have := k.isLt;omega
  have sep' : x+2*k.val+n*(2*n)≤dest+2*j.val := by
    have he : n*(2*n)=2*(n*n) := by ring
    have := k.isLt;omega
  obtain ⟨u,o,eo,hh,cu,copy,fr,oi,orr⟩:=exact_copy n 1 n n (x+2*k.val) (dest+2*j.val) {m with pc:=0}
    rfl args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2.1 args.2.2.2.2.2 width width (Or.inl sep')
  have ex:=execute_sequence (program arguments) rowCopyProgram s m o _ u em.1 em.2.1 eo
  refine ⟨_,_,ex,halted_sequence _ _ _ hh,?_,?_⟩
  · change 10+1+u≤28*n+36
    omega
  have addr (base : ℕ) (l : Fin n) (r : ℕ) : base+2*l.val+r*(2*n)=word n base l.val r := by
    unfold word;ring
  have ax (base : ℕ) (l r : Fin n) : base+2*(r.val*n+l.val)=word n base l.val r.val := by
    unfold word;ring
  have outside (a : ℕ) (ha : ∀ i : ℕ,i<n → ∀ u : ℕ,u<2 → a≠word n dest j.val i+u) :
      Outside n 1 n (dest+2*j.val) a := by
    intro r hr
    rw [addr]
    have h0:=ha r hr 0 (by decide)
    have h1:=ha r hr 1 (by decide)
    omega
  constructor
  · apply PiLp.ext;intro r
    have row (bit : ℕ) (hb : bit<2) : o.memory (word n dest j.val r.val+bit)=s.memory (word n x k.val r.val+bit) := by
      have cpy:=copy r.val r.isLt bit hb
      simpa only [addr,sm] using cpy
    change Complex.mk (o.memory _) (o.memory _)=Complex.mk (s.memory _) (s.memory _)
    rw [ax dest j r,ax x k r]
    exact Complex.ext (by simpa using row 0 (by decide)) (row 1 (by decide))
  · intro i ij
    apply PiLp.ext;intro r
    have row (bit : ℕ) (hb : bit<2) : o.memory (word n dest i.val r.val+bit)=s.memory (word n dest i.val r.val+bit) := by
      apply (fr _ _).trans (congrFun sm _)
      apply outside
      intro r' hr v hv e
      exact ij (Fin.ext (same_word i.isLt j.isLt hb hv e).2.1)
    change Complex.mk (o.memory _) (o.memory _)=Complex.mk (s.memory _) (s.memory _)
    rw [ax dest i r]
    exact Complex.ext (by simpa using row 0 (by decide)) (row 1 (by decide))
  · intro a ha
    apply (fr a _).trans (congrFun sm a)
    apply outside
    intro r hr v hv
    have bounds:=NLARootAssemblyCoordinateRound.word_bounded n dest j r v hr hv
    omega
  · exact fun i h=>(oi i (by omega)).trans (hi i h)
  · exact fun i h=>(orr i (by omega)).trans (congrFun hre i)

end NLARootAssemblyRetainedGather
end
