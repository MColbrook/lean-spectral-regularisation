module

public import SpectralRegularisation.Implementation.RootBatchReferenceActiveCandidateDataWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialSweepRadixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed

def emitCandidateBlock (side:Bool):=Scan.code 190451 191410 (targetColumnStep side)
structure CandidateBlockPrefix {n k r:ℕ} (side:Bool) (x:Fin k→ℂ) (c:Fin r→ℂ) (z:ℂ) (tgt:Fin n)
    (I:GridKey) (T h s M B:ℕ) (a:MachineState) (j:ℕ) (f:MachineState):Prop where
  data:ActiveCandidateData side x c z tgt I T h s M B f
  words:∀ i,i<j → ∀ e,e<s → NLAPolynomialDegree.readComplex f.memory (B+2*(i*s)) e=
    paddedCoefficient x c (if side then star z else z) T h I i e
  outside:∀ y,y<B ∨ B+2*(j*s)≤y → f.memory y=a.memory y
  ix:∀ q,targetColumnIKept q → f.indices q=a.indices q
  regs:∀ q,maskReKept q → f.registers q=a.registers q

theorem emit_candidate_block {n k r T h s M B:ℕ} (side:Bool) (x:Fin k→ℂ) (c:Fin r→ℂ) (z:ℂ) (tgt:Fin n)
    (I:GridKey) (a:MachineState) (data:ActiveCandidateData side x c z tgt I T h s M B a) (zero:a.indices 190451=0):
    ∃ t f,execute (emitCandidateBlock side) t {a with pc:=0}=some f ∧ Halted (emitCandidateBlock side) f ∧
      t≤M*(14*s+67)+1 ∧ (∀ i,i<M → ∀ e,e<s → NLAPolynomialDegree.readComplex f.memory (B+2*(i*s)) e=
        paddedCoefficient x c (if side then star z else z) T h I i e) ∧
      (∀ y,y<B ∨ B+2*(M*s)≤y → f.memory y=a.memory y) ∧
      (∀ q,targetColumnIKept q → f.indices q=a.indices q) ∧ ∀ q,maskReKept q → f.registers q=a.registers q:=by
  let Inv:=CandidateBlockPrefix side x c z tgt I T h s M B a
  have step(j:ℕ)(g:MachineState)(_fit:j<M)(v:Inv j g)(cur:g.indices 190451=j)(_max:g.indices 191410=M):
      ∃ t f,execute (targetColumnStep side) t {g with pc:=0}=some f ∧ Halted (targetColumnStep side) f ∧ t≤14*s+65 ∧
        Inv (j+1) f ∧ f.indices 190451=j+1 ∧ f.indices 191410=M:=by
    let g0:MachineState:={g with pc:=0}
    have old:ActiveCandidateData side x c z tgt I T h s M B g0:=v.data.copy (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    obtain ⟨t,f,go,hf,cost,advance,row,frame,ix,regs⟩:=physical_target_column side x c z tgt I j g0 rfl old.length old.rank
      old.zero old.bin old.enabled old.target cur old.dimension old.point (fun fit=>old.coeff ⟨j,fit⟩) old.center old.width
    rw [old.dest] at row frame
    have fresh:=old.copy ix regs (fun y low=>frame y (Or.inl (by omega)))
    refine ⟨t,f,go,hf,cost,⟨fresh,?_,?_,fun q safe=>(ix q safe).trans (v.ix q safe),
      fun q safe=>(regs q safe).trans (v.regs q safe)⟩,advance,fresh.common⟩
    · intro i used e et
      by_cases now:i=j
      · subst i;exact row e et
      · have prev:i<j:=by omega
        have room:=Nat.mul_le_mul_right s prev
        change (i+1)*s≤j*s at room
        rw [Nat.add_mul,Nat.one_mul] at room
        have keep:NLAPolynomialDegree.readComplex f.memory (B+2*(i*s)) e=NLAPolynomialDegree.readComplex g0.memory (B+2*(i*s)) e:=by
          apply read_complex_words <;>apply frame <;>left <;>omega
        exact keep.trans (v.words i prev e et)
    · intro y outside
      rw [Nat.add_mul,Nat.one_mul] at outside
      exact (frame y (by omega)).trans (v.outside y (by omega))
  have init:Inv 0 a:=⟨data,by intro i lt;omega,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  obtain ⟨t,f,go,hf,price,done,_,_⟩:=scan_by_local_price 190451 191410 M (targetColumnStep side) Inv (fun _=>14*s+65) step a init zero data.common
  exact ⟨t,_,go,hf,by simpa using price,done.words,done.outside,done.ix,done.regs⟩
end NLARootBatch.MomentGeometry
end
