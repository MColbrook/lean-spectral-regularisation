module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSeparateWritesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.MomentConstruction
open scoped BigOperators
theorem scan_distinct_writes {ι:Type} (row limit n:ℕ)(body:Program)(p:ι→ℕ)(v:ι→ℂ)
    (selected:ι→Prop)(visit:ι→ℕ)(fee:ℕ→ℕ)(K:ℕ→MachineState→Prop)(a:MachineState)
    (apart:∀ i j,selected i → selected j → visit i<visit j → p i+2≤p j ∨ p j+2≤p i)
    (applyStep:∀ k s,k<n → K k s → Writes p v (fun i=>selected i ∧ visit i<k) a s →
      s.indices row=k → s.indices limit=n →
      ∃ ticks f,execute body ticks {s with pc:=0}=some f ∧ Halted body f ∧ ticks≤fee k ∧ K (k+1) f ∧
        Writes p v (fun i=>selected i ∧ visit i=k) s f ∧ f.indices row=k+1 ∧ f.indices limit=n)
    (start:K 0 a)(zero:a.indices row=0)(total:a.indices limit=n):
    ∃ t f,execute (Scan.code row limit body) t {a with pc:=0}=some {f with pc:=Scan.finish body} ∧
      Halted (Scan.code row limit body) {f with pc:=Scan.finish body} ∧ t≤(∑ j∈Finset.range n,(fee j+2))+1 ∧
      K n f ∧ Writes p v (fun i=>selected i ∧ visit i<n) a f ∧ f.indices row=n ∧ f.indices limit=n := by
  let I:=fun k (s:MachineState)=>K k s ∧ Writes p v (fun i=>selected i ∧ visit i<k) a s
  have init:I 0 a:=⟨start,(Writes.empty p v a).mono (fun i=>by simp)⟩
  have advance(k:ℕ)(s:MachineState)(lt:k<n)(hist:I k s)(rr:s.indices row=k)(lim:s.indices limit=n):
      ∃ l f,execute body l {s with pc:=0}=some f ∧ Halted body f ∧ l≤fee k ∧ I (k+1) f ∧ f.indices row=k+1 ∧ f.indices limit=n := by
    obtain ⟨t,f,run,hf,cost,next,write,out,last⟩:=applyStep k s lt hist.1 hist.2 rr lim
    refine ⟨t,f,run,hf,cost,⟨next,hist.2.join write ?_ ?_⟩,out,last⟩
    · intro i;constructor
      · intro h;by_cases e:visit i=k
        · exact Or.inr ⟨h.1,e⟩
        · exact Or.inl ⟨h.1,by omega⟩
      · rintro (⟨hi,hj⟩|⟨hi,hj⟩) <;> exact ⟨hi,by omega⟩
    · intro i j hi hj;exact apart i j hi.1 hj.1 (hj.2 ▸ hi.2)
  obtain ⟨t,f,ex,hf,bill,last,rank,size⟩:=scan_by_local_price row limit n body I fee advance a init zero total
  exact ⟨t,f,ex,hf,bill,last.1,last.2,rank,size⟩
end NLARootBatch.LocalTarget
end
