module
import all C13CliqueSevenPairCertificates

/-! Christian Hissibini, private. Every attached row with three
neighbors belongs to a consecutive group or one of the eight mixed forms. -/
namespace Erdos556External.C13CliqueSevenTripleTypes

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueSevenOffRows
open C13CliqueSevenBandPaths C13CliqueSevenPairCertificates
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {f : Fin 7 ↪ Fin n}

def NearLeft (M : Shortest G f 5) (z : Fin n) : Prop :=
  {0,1,2} ⊆ slots M z ∨ {1,2,3} ⊆ slots M z

def NearRight (M : Shortest G f 5) (z : Fin n) : Prop :=
  {M.length-3,M.length-2,M.length-1} ⊆ slots M z ∨ {M.length-2,M.length-1,M.length} ⊆ slots M z

def MixedLeft (M : Shortest G f 5) (z : Fin n) : Prop :=
  (Matches M z .left018 ∨ Matches M z .left019) ∨
    (Matches M z .left029 ∨ Matches M z .left129)

def MixedRight (M : Shortest G f 5) (z : Fin n) : Prop :=
  (Matches M z .right189 ∨ Matches M z .right089) ∨
    (Matches M z .right079 ∨ Matches M z .right078)

private theorem fit {M : Shortest G f 5} {z : Fin n} {q : Nat} (hit : q∈slots M z) :
    q ≤ M.length := by
  obtain ⟨i,rfl,_⟩ := (witnessed M z q).mp hit
  exact Nat.le_of_lt_succ i.isLt

private theorem around (M : Shortest G f 5) {z : Fin n}
    (out : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex)
    (live : 0 < (attachments G f z).card) :
    (∀ v∈slots M z,v ≤ 3 ∨ M.length-1 ≤ v) ∨ (∀ v∈slots M z,v ≤ 1 ∨ M.length-3 ≤ v) := by
  classical
  obtain ⟨b,has⟩ := Finset.card_pos.mp live
  have contact := attached has
  by_cases same : b=M.route.a
  · right
    intro v hv
    obtain ⟨i,rfl,edge⟩ := (witnessed M z v).mp hv
    by_contra! no
    exact C13CliqueSevenLongGeometry.no_late_attachment M i (by omega) (by omega)
      z out fresh edge b M.route.b contact M.route.last (same.symm ▸ M.route.distinct)
  left
  intro v hv
  obtain ⟨i,rfl,edge⟩ := (witnessed M z v).mp hv
  by_contra! no
  exact C13CliqueSevenLongGeometry.no_early_attachment M i (by omega) (by omega)
    z out fresh ((G.symm _ _).trans edge) M.route.a b M.route.first contact (Ne.symm same)

theorem can_right_two (M : Shortest G f 5) (long : 11 ≤ M.length) {z : Fin n}
    (out : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex)
    (live : 0 < (attachments G f z).card) (mark : 2 ≤ (attachments G f M.route.x).card) :
    M.length-2∉slots M z := by
  intro hit
  obtain ⟨i,eq,edge⟩ := (witnessed M z _).mp hit
  obtain ⟨a,b,ne,edgeA,edgeB⟩ := distinct_labels mark live
  exact C13CliqueSevenLongGeometry.no_early_attachment M i (by omega) (by omega)
    z out fresh ((G.symm _ _).trans edge) a b edgeA edgeB ne

theorem can_left_two (M : Shortest G f 5) (long : 11 ≤ M.length) {z : Fin n}
    (out : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex)
    (live : 0 < (attachments G f z).card) (mark : 2 ≤ (attachments G f M.route.y).card) :
    2∉slots M z := by
  intro hit
  obtain ⟨i,eq,edge⟩ := (witnessed M z _).mp hit
  obtain ⟨a,b,ne,edgeA,edgeB⟩ := distinct_labels mark live
  exact C13CliqueSevenLongGeometry.no_late_attachment M i (by omega) (by omega)
    z out fresh edge b a edgeB edgeA ne.symm

theorem near_left_matches {M : Shortest G f 5} {z : Fin n} (h : NearLeft M z) : Matches M z .left12 := by
  intro i hi
  have slotsI : i=1 ∨ i=2 := by simpa [bandSlots] using hi
  rcases slotsI with rfl|rfl <;> change _∈slots M z <;>
    rcases h with h|h <;> apply h <;> simp [bandIndex]

theorem near_right_matches {M : Shortest G f 5} {z : Fin n} (h : NearRight M z) : Matches M z .right78 := by
  intro i hi
  have slotsI : i=7 ∨ i=8 := by simpa [bandSlots] using hi
  rcases slotsI with rfl|rfl <;> change _∈slots M z <;>
    rcases h with h|h <;> apply h <;> simp [bandIndex]

theorem classify (M : Shortest G f 5) (long : 11 ≤ M.length) {z : Fin n}
    (out : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex)
    (live : 0 < (attachments G f z).card) (three : 3 ≤ (slots M z).card) :
    NearLeft M z ∨ NearRight M z ∨ MixedLeft M z ∨ MixedRight M z := by
  classical
  let S := slots M z
  let p := M.length
  change 3 ≤ S.card at three
  rcases narrow_or_boundary M long out fresh with ⟨a,sub⟩|⟨a,c,sum,sub⟩
  · have whole : S=Finset.Icc a (a+2) :=
      Finset.eq_of_subset_of_card_le sub (by rw [Nat.card_Icc];omega)
    have first : a∈S := by rw [whole];simp
    have last : a+2∈S := by rw [whole];simp
    have lastFit := fit last
    change a+2 ≤ p at lastFit
    rcases around M out fresh live with near|near
    · have h1 := near a first
      have h2 := near (a+2) last
      have either : a=0 ∨ a=1 := by omega
      left
      rcases either with rfl|rfl
      · exact Or.inl (le_of_eq ((whole.trans (by decide +kernel)).symm))
      exact Or.inr (le_of_eq ((whole.trans (by decide +kernel)).symm))
    have h1 := near a first
    have h2 := near (a+2) last
    have either : a=p-3 ∨ a=p-2 := by omega
    right;left
    rcases either with rfl|rfl
    · left
      rw [show slots M z=S from rfl,whole]
      intro v hv
      simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton] at hv ⊢
      omega
    right
    rw [show slots M z=S from rfl,whole]
    intro v hv
    simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton] at hv ⊢
    omega
  let L := S.filter (fun i=>i ≤ 2)
  let R := S.filter (fun i=>p-2 ≤ i)
  have aCap : a ≤ 2 := by omega
  have cCap : c ≤ 2 := by omega
  have range (i : Nat) (hi : i∈S) : i ≤ a ∨ p-c ≤ i ∧ i ≤ p := by
    have room := Finset.mem_union.mp (sub hi)
    rcases room with left|right
    · exact Or.inl (Finset.mem_Icc.mp left).2
    exact Or.inr (Finset.mem_Icc.mp right)
  have union : L∪R=S := by
    ext i
    simp only [L,R,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun h=>h.elim And.left And.left,fun h=>by
      have r := range i h
      rcases r with here|there
      · exact Or.inl ⟨h,by omega⟩
      exact Or.inr ⟨h,by omega⟩⟩
  have apart : Disjoint L R := Finset.disjoint_left.mpr (by
    intro i left right
    have := (Finset.mem_filter.mp left).2
    have := (Finset.mem_filter.mp right).2
    omega)
  have mass := Finset.card_union_of_disjoint apart
  rw [union] at mass
  by_cases eL : L=∅
  · have sub' : S⊆Finset.Icc (p-2) p := by
      intro i hi
      have h : i∈L∪R := union.symm ▸ hi
      have r : i∈R := by simpa [eL] using h
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp r).2,fit hi⟩
    have whole : S=Finset.Icc (p-2) p :=
      Finset.eq_of_subset_of_card_le sub' (by rw [Nat.card_Icc];omega)
    right;left;right
    rw [show slots M z=S from rfl,whole]
    intro i hi
    simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton] at hi ⊢
    omega
  by_cases eR : R=∅
  · have sub' : S⊆Finset.Icc 0 2 := by
      intro i hi
      have h : i∈L∪R := union.symm ▸ hi
      have l : i∈L := by simpa [eR] using h
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Finset.mem_filter.mp l).2⟩
    have whole : S=Finset.Icc 0 2 :=
      Finset.eq_of_subset_of_card_le sub' (by rw [Nat.card_Icc];omega)
    left;left
    exact le_of_eq ((whole.trans (by decide +kernel)).symm)
  by_cases twoL : 2 ≤ L.card
  · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr eL
    obtain ⟨j,hj,ne⟩ := Finset.exists_mem_ne (show 1 < L.card by omega) i
    obtain ⟨k,hk⟩ := Finset.nonempty_iff_ne_empty.mpr eR
    have iS := Finset.mem_of_mem_filter _ hi
    have jS := Finset.mem_of_mem_filter _ hj
    have kS := Finset.mem_of_mem_filter _ hk
    have hi : i ≤ 2 := (Finset.mem_filter.mp hi).2
    have hj : j ≤ 2 := (Finset.mem_filter.mp hj).2
    have hk : p-2 ≤ k := (Finset.mem_filter.mp hk).2
    have upper := fit kS
    have spaceI := separated out fresh iS kS (by omega)
    have spaceJ := separated out fresh jS kS (by omega)
    have profile :
        (0∈S ∧ 1∈S ∧ p-1∈S) ∨ (0∈S ∧ 1∈S ∧ p∈S) ∨
        (0∈S ∧ 2∈S ∧ p∈S) ∨ (1∈S ∧ 2∈S ∧ p∈S) := by
      have values :
          (((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) ∧ (k=p-1 ∨ k=p)) ∨
          (((i=0 ∧ j=2) ∨ (i=2 ∧ j=0)) ∧ k=p) ∨
          (((i=1 ∧ j=2) ∨ (i=2 ∧ j=1)) ∧ k=p) := by omega
      rcases values with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,rfl|rfl⟩|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,rfl⟩|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,rfl⟩ <;> tauto
    right;right;left
    rcases profile with ⟨q₀,q₁,q₈⟩|⟨q₀,q₁,q₉⟩|⟨q₀,q₂,q₉⟩|⟨q₁,q₂,q₉⟩
    · left;left
      intro i h
      simp only [bandSlots,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> assumption
    · left;right
      intro i h
      simp only [bandSlots,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> assumption
    · right;left
      intro i h
      simp only [bandSlots,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> assumption
    right;right
    intro i h
    simp only [bandSlots,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption
  have twoR : 2 ≤ R.card := by omega
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr eR
  obtain ⟨j,hj,ne⟩ := Finset.exists_mem_ne (show 1 < R.card by omega) i
  obtain ⟨k,hk⟩ := Finset.nonempty_iff_ne_empty.mpr eL
  have iS := Finset.mem_of_mem_filter _ hi
  have jS := Finset.mem_of_mem_filter _ hj
  have kS := Finset.mem_of_mem_filter _ hk
  have hi : p-2 ≤ i := (Finset.mem_filter.mp hi).2
  have hj : p-2 ≤ j := (Finset.mem_filter.mp hj).2
  have hk : k ≤ 2 := (Finset.mem_filter.mp hk).2
  have iFit := fit iS
  have jFit := fit jS
  have spaceI := separated out fresh kS iS (by omega)
  have spaceJ := separated out fresh kS jS (by omega)
  have profile :
      (1∈S ∧ p-1∈S ∧ p∈S) ∨ (0∈S ∧ p-1∈S ∧ p∈S) ∨
      (0∈S ∧ p-2∈S ∧ p∈S) ∨ (0∈S ∧ p-2∈S ∧ p-1∈S) := by
    have values :
        (((i=p-1 ∧ j=p) ∨ (i=p ∧ j=p-1)) ∧ (k=0 ∨ k=1)) ∨
        (((i=p-2 ∧ j=p) ∨ (i=p ∧ j=p-2)) ∧ k=0) ∨
        (((i=p-2 ∧ j=p-1) ∨ (i=p-1 ∧ j=p-2)) ∧ k=0) := by omega
    rcases values with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,rfl|rfl⟩|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,rfl⟩|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,rfl⟩ <;> tauto
  right;right;right
  rcases profile with ⟨q₁,q₈,q₉⟩|⟨q₀,q₈,q₉⟩|⟨q₀,q₇,q₉⟩|⟨q₀,q₇,q₈⟩
  · left;left
    intro i h
    simp only [bandSlots,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption
  · left;right
    intro i h
    simp only [bandSlots,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption
  · right;left
    intro i h
    simp only [bandSlots,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption
  right;right
  intro i h
  simp only [bandSlots,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> assumption

#print axioms classify
end Erdos556External.C13CliqueSevenTripleTypes
