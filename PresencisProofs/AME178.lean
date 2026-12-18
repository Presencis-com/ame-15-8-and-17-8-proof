module

public import PresencisProofs.GF8AME
public import PresencisProofs.AME178Chunk0
public import PresencisProofs.AME178Chunk1
public import PresencisProofs.AME178Chunk2
public import PresencisProofs.AME178Chunk3
public import PresencisProofs.AME178Chunk4
public import PresencisProofs.AME178Chunk5
public import PresencisProofs.AME178Chunk6
public import PresencisProofs.AME178Chunk7
public import PresencisProofs.AME178Chunk8
public import PresencisProofs.AME178Chunk9
public import PresencisProofs.AME178Chunk10
public import PresencisProofs.AME178Chunk11
public import PresencisProofs.AME178Chunk12
public import PresencisProofs.AME178Chunk13
public import PresencisProofs.AME178Chunk14
public import PresencisProofs.AME178Chunk15
public import PresencisProofs.AME178Chunk16
public import PresencisProofs.AME178Chunk17
public import PresencisProofs.AME178Chunk18
public import PresencisProofs.AME178Chunk19

/-!
# Formal Proof of `OpenQuantumProblem35.ame_17_8 : ExistsAME 17 8`

Combines the 20 parallel kernel-checked chunks (1,430 canonical `C_17`-circulant
left-inverse certificates over `GF(8) = F_2[x]/(x^3 + x + 1)` covering all
`C(17, 8) = 24,310` eight-party bipartitions, surpassing the `N <= 2q = 16` bound
for even prime power `q = 8`) via `existsAME_of_circulant_certs`.
Zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section

namespace PresencisGF8AME

def row0_17 : List F8 :=
  [.f0, .f1, .f2, .f6, .f1, .f6, .f2, .f2, .f2, .f2, .f2, .f2, .f6, .f1, .f6, .f2, .f1]

def allCerts17 : List CutCert :=
  AME178Chunk0Certs ++ AME178Chunk1Certs ++ AME178Chunk2Certs ++ AME178Chunk3Certs ++
  AME178Chunk4Certs ++ AME178Chunk5Certs ++ AME178Chunk6Certs ++ AME178Chunk7Certs ++
  AME178Chunk8Certs ++ AME178Chunk9Certs ++ AME178Chunk10Certs ++ AME178Chunk11Certs ++
  AME178Chunk12Certs ++ AME178Chunk13Certs ++ AME178Chunk14Certs ++ AME178Chunk15Certs ++
  AME178Chunk16Certs ++ AME178Chunk17Certs ++ AME178Chunk18Certs ++ AME178Chunk19Certs

lemma row0_17_sym : ∀ i j : Fin 17, circEntry 17 row0_17 i.1 j.1 = circEntry 17 row0_17 j.1 i.1 := by
  decide

set_option maxRecDepth 4000000 in
lemma allCerts17_len : allCerts17.length * 17 = Nat.choose 17 (17 / 2) := by
  simp only [allCerts17, List.length_append]
  decide

set_option maxRecDepth 4000000 in
lemma allCerts17_strict : checkCertListMasksStrict allCerts17 = true := by
  decide

lemma allCerts17_ok : allCerts17.all (checkOneCert 17 (17 / 2) row0_17) = true := by
  simp only [allCerts17, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨AME178Chunk0_ok, AME178Chunk1_ok⟩, AME178Chunk2_ok⟩,
    AME178Chunk3_ok⟩, AME178Chunk4_ok⟩, AME178Chunk5_ok⟩, AME178Chunk6_ok⟩,
    AME178Chunk7_ok⟩, AME178Chunk8_ok⟩, AME178Chunk9_ok⟩, AME178Chunk10_ok⟩,
    AME178Chunk11_ok⟩, AME178Chunk12_ok⟩, AME178Chunk13_ok⟩, AME178Chunk14_ok⟩,
    AME178Chunk15_ok⟩, AME178Chunk16_ok⟩, AME178Chunk17_ok⟩, AME178Chunk18_ok⟩,
    AME178Chunk19_ok⟩

end PresencisGF8AME

namespace OpenQuantumProblem35

/-- Machine-checked proof of `AME(17, 8)` via the symmetric `C_17` circulant graph state
over `GF(8) = F_2[x]/(x^3 + x + 1)` using only `{1, 2, 6}`, with first row
`[0, 1, 2, 6, 1, 6, 2, 2, 2, 2, 2, 2, 6, 1, 6, 2, 1]`. -/
theorem ame_17_8 : ExistsAME 17 8 :=
  PresencisGF8AME.existsAME_of_circulant_certs
    17 (by decide) (by decide)
    PresencisGF8AME.row0_17
    PresencisGF8AME.row0_17_sym
    PresencisGF8AME.allCerts17
    PresencisGF8AME.allCerts17_len
    PresencisGF8AME.allCerts17_strict
    PresencisGF8AME.allCerts17_ok

end OpenQuantumProblem35
