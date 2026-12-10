module

public import SpectralRegularisation.Implementation.RootAssemblyQRLiterallyComputedPassWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQRTwoPassArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyQRPhysicalPassBridgeWork
public import SpectralRegularisation.Implementation.RootAssemblyQRPrefixOperatorCapWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator InnerProduct

theorem physically_compute_pass_with_arena {n k:ℕ} (next:k<n) (x:Fin n→EuclideanSpace ℂ (Fin n))
    (b:Fin n→ℕ) (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ) (a:MachineState)
    (pc:a.pc=0) (bits:a.indices 178103=b ⟨k,next⟩) (input:qrWords a (a.indices 178120) n=x ⟨k,next⟩)
    (span:a.indices 178120+2*n≤a.indices 31) (cert:QRPrefix next.le x b A R)
    (ordered:∀ i j:Fin n,i<j → b j≤b i) (normalized:‖x ⟨k,next⟩‖≤2)
    (pr ad:Bool→ℕ→ℕ→ℝ) (prExact:∀ i l,groupEntry pr i.val l.val=A i l)
    (adExact:∀ i l,groupEntry ad i.val l.val=Aᴴ i l)
    (prStored:QRTableSource a false n k (b ⟨k,next⟩) pr) (adStored:QRTableSource a true n k (b ⟨k,next⟩) ad):
    ∃ (t:ℕ) (f:MachineState),execute qrTwoPass t a=some f ∧ Halted qrTwoPass f ∧
      t≤52000*(n+1)*(b ⟨k,next⟩+1)+36*n+67 ∧ f.indices 31=a.indices 31+24*n+20*k ∧ QRTableFrame a f ∧ Nonempty (CompletedQRPass next x b A f):=by
  have cap:=prefix_operator_cap next x b A R cert ordered prStored.budget
  obtain ⟨t,f,run,halt,clock,area,h⟩:=qr_two_pass_with_arena a pc A pr ad prExact adExact prStored adStored span
    (by rw [input];exact normalized) cap
  exact ⟨t,f,run,halt,clock,area,h.frame,⟨completed_of_physical next x b A a f prStored.rank prStored.dim bits input h⟩⟩
end NLARootMixedQR
end
