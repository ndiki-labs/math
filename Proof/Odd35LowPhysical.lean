module
import all Odd35LowData

namespace Erdos556External.Odd35LowPhysical
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd35LowData
open scoped Classical
set_option autoImplicit false
universe u

def extras {α : Type u} (b c : α) (i : Fin 2) : α := if i=0 then b else c

theorem extras_inj {α : Type u} (b c : α) (different : b≠c) :
    Function.Injective (extras b c) := by
  intro i j eq
  have cases (x : Fin 2) : x=0 ∨ x=1 := by omega
  rcases cases i with rfl|rfl <;> rcases cases j with rfl|rfl <;> simp_all [extras,different.symm]

def labels {V : Type u} {p q : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj (q+1)} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (b c : Exterior P Q apart) : Label q→V :=
  Fin.append (m:=q+1) (n:=2) Q.vertex (fun k=>(extras b c k).val.val)

theorem labels_inj {V : Type u} {p q : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj (q+1)} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (b c : Exterior P Q apart) (different : b≠c) : Function.Injective (labels b c) := by
  intro i
  refine Fin.addCases (m:=q+1) (n:=2) ?_ ?_ i
  · intro a j
    refine Fin.addCases (m:=q+1) (n:=2) ?_ ?_ j
    · intro d h
      simp only [labels,Fin.append_left] at h
      exact congrArg (Fin.castAdd 2) (Q.injective h)
    intro d h
    simp only [labels,Fin.append_left,Fin.append_right] at h
    exact ((extras b c d).property a (Subtype.ext h)).elim
  intro a j
  refine Fin.addCases (m:=q+1) (n:=2) ?_ ?_ j
  · intro d h
    simp only [labels,Fin.append_left,Fin.append_right] at h
    exact ((extras b c a).property d (Subtype.ext h.symm)).elim
  intro d h
  simp only [labels,Fin.append_right] at h
  exact congrArg (Fin.natAdd (q+1)) (extras_inj b c different (Subtype.ext (Subtype.ext h)))

theorem away {V : Type u} {p q : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj (q+1)} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (b c : Exterior P Q apart) (i : Fin (p+1)) (j : Label q) : P.vertex i≠labels b c j := by
  refine Fin.addCases (m:=q+1) (n:=2) ?_ ?_ j
  · intro a
    rw [labels,Fin.append_left]
    exact apart i a
  intro a
  rw [labels,Fin.append_right]
  exact (extras b c a).val.property i

private theorem core_left {q : Nat} (i : Core q) : coreOf (Fin.castAdd 2 i)=some i := by
  unfold coreOf
  have smaller : (Fin.castAdd 2 i).val<q+1 := i.isLt
  rw [dite_eq_left smaller]
  rfl

private theorem core_right {q : Nat} (i : Fin 2) : coreOf (q:=q) (Fin.natAdd (q+1) i : Fin ((q+1)+2))=none := by
  unfold coreOf
  have gone : ¬(extTag q i).val<q+1 := by
    change ¬q+1+i.val<q+1
    omega
  exact dite_eq_right gone

theorem label_first {V : Type u} {p q : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj (q+1)} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (b c : Exterior P Q apart) : labels b c 0=Q.vertex 0 := by
  have eq : (0 : Label q)=Fin.castAdd 2 (0 : Core q) := Fin.ext (by simp)
  rw [eq,labels,Fin.append_left]

theorem label_last {V : Type u} {p q : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj (q+1)} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (b c : Exterior P Q apart) : labels b c (Fin.ofNat _ q)=Q.vertex ⟨q,by omega⟩ := by
  have eq : (Fin.ofNat (q+3) q : Label q)=Fin.castAdd 2 (⟨q,by omega⟩ : Core q) := by
    apply Fin.ext
    change q%(q+3)=q
    exact Nat.mod_eq_of_lt (by omega)
  rw [eq,labels,Fin.append_left]

private theorem stepAt {V : Type u} {q : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1))
    (i j : Core q) (successor : i.val+1=j.val) : G.Adj (Q.vertex i) (Q.vertex j) := by
  let t : Fin q := ⟨i.val,by have := j.isLt;omega⟩
  have one : t.castSucc=i := Fin.ext rfl
  have two : t.succ=j := Fin.ext successor
  have step : G.Adj (Q.vertex t.castSucc) (Q.vertex t.succ) := Q.step t
  rwa [one,two] at step

theorem known_real {V : Type u} {p q : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj (q+1)} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (b c : Exterior P Q apart) (S : Shape q) (off : S.off=missing G Q S.h)
    (bLinks : ∀ a,back S.b S.i S.j a=true ↔ G.Adj (Q.vertex a) b.val.val)
    (cLinks : ∀ a,back S.c S.i S.j a=true ↔ G.Adj (Q.vertex a) c.val.val)
    (i j : Label q) (hit : known S i j=true) :
    G.Adj (labels b c i) (labels b c j) := by
  classical
  revert hit
  refine Fin.addCases (m:=q+1) (n:=2) ?_ ?_ i
  · intro a
    refine Fin.addCases (m:=q+1) (n:=2) ?_ ?_ j
    · intro d hit
      simp only [known,core_left,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at hit
      rw [labels,Fin.append_left,Fin.append_left]
      rcases hit with (next|prev)|⟨localEdge,free⟩
      · exact stepAt G Q a d next
      · exact (stepAt G Q d a prev).symm
      by_contra absent
      apply free
      rw [off]
      by_cases lt : a<d
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [normalized,lt] using localEdge,by simpa [normalized,lt] using absent⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [normalized,lt] using localEdge,
        by simpa [normalized,lt] using (fun edge=>absent edge.symm : ¬G.Adj (Q.vertex d) (Q.vertex a))⟩
    intro d hit
    have options : d=0 ∨ d=1 := by omega
    rcases options with rfl|rfl
    · simpa [labels,extras] using (bLinks a).mp (by simpa [known,core_left,core_right,extTag] using hit)
    simpa [labels,extras] using (cLinks a).mp (by simpa [known,core_left,core_right,extTag] using hit)
  intro a
  refine Fin.addCases (m:=q+1) (n:=2) ?_ ?_ j
  · intro d hit
    have options : a=0 ∨ a=1 := by omega
    rcases options with rfl|rfl
    · simpa [labels,extras] using ((bLinks d).mp (by simpa [known,core_left,core_right,extTag] using hit)).symm
    simpa [labels,extras] using ((cLinks d).mp (by simpa [known,core_left,core_right,extTag] using hit)).symm
  intro d hit
  simp [known,core_right] at hit

theorem upper_real {V : Type u} {p q : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj (q+1)} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (b c : Exterior P Q apart) (S : Shape q) (off : S.off=missing G Q S.h)
    (bLinks : ∀ a,back S.b S.i S.j a=true ↔ G.Adj (Q.vertex a) b.val.val)
    (cLinks : ∀ a,back S.c S.i S.j a=true ↔ G.Adj (Q.vertex a) c.val.val)
    (i j : Label q) (hit : G.Adj (labels b c i) (labels b c j)) : upper S i j=true := by
  classical
  revert hit
  refine Fin.addCases (m:=q+1) (n:=2) ?_ ?_ i
  · intro a
    refine Fin.addCases (m:=q+1) (n:=2) ?_ ?_ j
    · intro d hit
      simp only [upper,core_left,decide_eq_true_eq]
      simp only [labels,Fin.append_left] at hit
      refine ⟨fun same=>G.irrefl (same ▸ hit),?_⟩
      rw [off]
      intro missingEdge
      have absent := (Finset.mem_filter.mp missingEdge).2.2
      by_cases lt : a<d
      · exact absent (by simpa [normalized,lt] using hit)
      exact absent (by simpa [normalized,lt] using hit.symm)
    intro d hit
    have options : d=0 ∨ d=1 := by omega
    rcases options with rfl|rfl
    · simpa [upper,core_left,core_right,extTag] using (bLinks a).mpr (by simpa [labels,extras] using hit)
    simpa [upper,core_left,core_right,extTag] using (cLinks a).mpr (by simpa [labels,extras] using hit)
  intro a
  refine Fin.addCases (m:=q+1) (n:=2) ?_ ?_ j
  · intro d hit
    have options : a=0 ∨ a=1 := by omega
    rcases options with rfl|rfl
    · simpa [upper,core_left,core_right,extTag] using (bLinks d).mpr (by simpa [labels,extras] using hit.symm)
    simpa [upper,core_left,core_right,extTag] using (cLinks d).mpr (by simpa [labels,extras] using hit.symm)
  intro d hit
  simp only [upper,core_right,decide_eq_true_eq]
  exact fun same=>G.irrefl ((congrArg (labels b c) same) ▸ hit)

#print axioms known_real
#print axioms upper_real
end Erdos556External.Odd35LowPhysical
