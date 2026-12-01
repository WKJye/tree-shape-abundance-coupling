import MarkedProfile
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.BigOperators.Fin

/-! Unordered marks in uniform plane full binary trees. The reduced tree
has one slot at each skeleton node, including the root stem. -/
namespace Research.MultiMarked
open Research.Catalan Research.CatalanGap Finset
noncomputable section
open Classical

/-- The leaf positions are distinct even at isomorphic sister subtrees. -/
def Leaf : Tree → Type
  | .leaf => Unit
  | .branch a b => Leaf a ⊕ Leaf b

instance leafFin (t : Tree) : Fintype (Leaf t) := by
  induction t with
  | leaf => exact inferInstanceAs (Fintype Unit)
  | branch a b ia ib => exact inferInstanceAs (Fintype (Leaf a ⊕ Leaf b))

theorem leaf_count (t : Tree) : Fintype.card (Leaf t) = t.leaves := by
  induction t with
  | leaf => exact Fintype.card_unit
  | branch a b ia ib => simp only [Leaf,Tree.leaves,Fintype.card_sum,ia,ib]

/-- A rooted tree with every leaf selected or unselected. -/
inductive Painted where
  | leaf (chosen : Bool)
  | branch (left right : Painted)

def Painted.tree : Painted → Tree
  | .leaf _ => .leaf
  | .branch a b => .branch a.tree b.tree

def Painted.flags : (p : Painted) → Leaf p.tree → Bool
  | .leaf c => fun _ => c
  | .branch a b => Sum.elim a.flags b.flags

def paint : (t : Tree) → (Leaf t → Bool) → Painted
  | .leaf, s => .leaf (s ())
  | .branch a b, s => .branch (paint a (s ∘ Sum.inl)) (paint b (s ∘ Sum.inr))

private theorem paint_back (p : Painted) : paint p.tree p.flags = p := by
  induction p with
  | leaf => rfl
  | branch a b ia ib => exact congrArg₂ Painted.branch ia ib

private def bundle (p : Painted) : Σ t : Tree, Leaf t → Bool := ⟨p.tree,p.flags⟩
private def joinBundle (a b : Σ t : Tree, Leaf t → Bool) : Σ t : Tree, Leaf t → Bool :=
  ⟨.branch a.1 b.1,Sum.elim a.2 b.2⟩

private theorem bundle_back (t : Tree) (s : Leaf t → Bool) : bundle (paint t s) = ⟨t,s⟩ := by
  induction t with
  | leaf => congr 1
  | branch a b ia ib =>
    change joinBundle (bundle (paint a _)) (bundle (paint b _)) = _
    rw [ia,ib]
    apply congrArg (fun g : Leaf (.branch a b) → Bool => (⟨.branch a b,g⟩ : Σ t : Tree, Leaf t → Bool))
    funext u
    cases u <;> rfl

def paintedEquiv : Painted ≃ Σ t : Tree, Leaf t → Bool where
  toFun := bundle
  invFun p := paint p.1 p.2
  left_inv := paint_back
  right_inv p := bundle_back p.1 p.2

/-- Positive selections are compressed into their binary forks and the
unary vertices that have one unmarked subtree on the side. -/
inductive Span where
  | tip
  | unary (right : Bool) (side : Tree) (child : Span)
  | fork (left right : Span)

def plain : Tree → Painted
  | .leaf => .leaf false
  | .branch a b => .branch (plain a) (plain b)

def Span.expand : Span → Painted
  | .tip => .leaf true
  | .unary false s t => .branch t.expand (plain s)
  | .unary true s t => .branch (plain s) t.expand
  | .fork a b => .branch a.expand b.expand

private def joinSpan : Tree ⊕ Span → Tree ⊕ Span → Tree ⊕ Span
  | .inl a,.inl b => .inl (.branch a b)
  | .inl a,.inr b => .inr (.unary true a b)
  | .inr a,.inl b => .inr (.unary false b a)
  | .inr a,.inr b => .inr (.fork a b)

def compress : Painted → Tree ⊕ Span
  | .leaf false => .inl .leaf
  | .leaf true => .inr .tip
  | .branch a b => joinSpan (compress a) (compress b)

private theorem compress_plain (t : Tree) : compress (plain t) = .inl t := by
  induction t <;> simp_all [compress,plain,joinSpan]

private theorem compress_expand (s : Span) : compress s.expand = .inr s := by
  induction s with
  | tip => rfl
  | unary b t s ih => cases b <;> simp [Span.expand,compress,compress_plain,ih,joinSpan]
  | fork a b ia ib => simp [Span.expand,compress,ia,ib,joinSpan]

private theorem uncompress (p : Painted) : Sum.elim plain Span.expand (compress p) = p := by
  induction p with
  | leaf b => cases b <;> rfl
  | branch a b ia ib =>
    cases ha : compress a <;> cases hb : compress b <;> simp [compress,ha,hb,joinSpan,Span.expand,plain] at * <;>
      exact ⟨ia,ib⟩

def spanEquiv : Painted ≃ Tree ⊕ Span where
  toFun := compress
  invFun := Sum.elim plain Span.expand
  left_inv := uncompress
  right_inv p := by cases p with | inl t => exact compress_plain t | inr s => exact compress_expand s

def Painted.selected : Painted → ℕ
  | .leaf c => if c then 1 else 0
  | .branch a b => a.selected+b.selected

/-- Edges in the union of the root-to-selected-leaf paths. An edge is used
exactly if the subtree below it contains at least one marked leaf. -/
def Painted.unionSize : Painted → ℕ
  | .leaf _ => 0
  | .branch a b => a.unionSize+b.unionSize+(if 0<a.selected then 1 else 0)+(if 0<b.selected then 1 else 0)

def Span.skeleton : Span → Tree
  | .tip => .leaf
  | .unary _ _ s => s.skeleton
  | .fork a b => .branch a.skeleton b.skeleton

def Span.links : Span → List (Bool × Tree)
  | .tip => []
  | .unary b t s => (b,t)::s.links
  | .fork a b => a.links++b.links

private theorem plain_stats (t : Tree) : (plain t).tree=t ∧ (plain t).selected=0 ∧ (plain t).unionSize=0 := by
  induction t with
  | leaf => exact ⟨rfl,rfl,rfl⟩
  | branch a b ia ib => simp [plain,Painted.tree,Painted.selected,Painted.unionSize,ia,ib]

private theorem leaf_pos (t : Tree) : 0<t.leaves := by induction t <;> simp_all [Tree.leaves]

theorem span_statistics (s : Span) :
    s.expand.selected = s.skeleton.leaves ∧
    s.expand.tree.leaves = s.skeleton.leaves + (s.links.map (fun q => q.2.leaves)).sum ∧
    s.expand.unionSize + 2 = s.links.length + 2*s.skeleton.leaves := by
  induction s with
  | tip => decide
  | unary b t s ih =>
    have hp := leaf_pos s.skeleton
    cases b <;> simp [Span.expand,Span.skeleton,Span.links,Painted.tree,Painted.selected,Painted.unionSize,
      plain_stats t,Tree.leaves,ih.1,hp] <;> omega
  | fork a b ia ib =>
    have ha := leaf_pos a.skeleton
    have hb := leaf_pos b.skeleton
    simp [Span.expand,Span.skeleton,Span.links,Painted.tree,Painted.selected,Painted.unionSize,Tree.leaves,
      ia.1,ib.1,ha,hb,List.sum_append]
    omega

abbrev Side := Bool × Tree

/-- One maximal rootward chain per node of the reduced full binary skeleton. -/
inductive Layout where
  | tip (chain : List Side)
  | fork (chain : List Side) (left right : Layout)

private def Layout.prepend (p : Side) : Layout → Layout
  | .tip w => .tip (p::w)
  | .fork w a b => .fork (p::w) a b

private def wrap : List Side → Span → Span
  | [],t => t
  | p::ps,t => .unary p.1 p.2 (wrap ps t)

def Span.layout : Span → Layout
  | .tip => .tip []
  | .unary b t s => s.layout.prepend (b,t)
  | .fork a b => .fork [] a.layout b.layout

def Layout.span : Layout → Span
  | .tip w => wrap w .tip
  | .fork w a b => wrap w (.fork a.span b.span)

private theorem prepend_span (w : Layout) (p : Side) :
    (w.prepend p).span = .unary p.1 p.2 w.span := by cases w <;> rfl

private theorem layout_span (s : Span) : s.layout.span = s := by
  induction s <;> simp_all [Span.layout,Layout.span,prepend_span,wrap]

private theorem prepend_wrap (w : List Side) (s : Span) :
    (wrap w s).layout = w.foldr Layout.prepend s.layout := by
  induction w <;> simp_all [wrap,Span.layout]

private theorem span_layout (t : Layout) : t.span.layout = t := by
  induction t with
  | tip w => rw [Layout.span,prepend_wrap]; induction w <;> simp_all [Layout.prepend,Span.layout]
  | fork w a b ia ib =>
    rw [Layout.span,prepend_wrap]
    simp only [Span.layout,ia,ib]
    induction w <;> simp_all [Layout.prepend]

def layoutEquiv : Span ≃ Layout := ⟨Span.layout,Layout.span,layout_span,span_layout⟩

def Slot : Tree → Type
  | .leaf => Unit
  | .branch a b => Unit ⊕ (Slot a ⊕ Slot b)

instance slotFin (t : Tree) : Fintype (Slot t) := by
  induction t with
  | leaf => exact inferInstanceAs (Fintype Unit)
  | branch a b ia ib => exact inferInstanceAs (Fintype (Unit ⊕ (Slot a ⊕ Slot b)))

theorem slot_count (t : Tree) : Fintype.card (Slot t) + 1 = 2*t.leaves := by
  induction t with
  | leaf => rfl
  | branch a b ia ib =>
    change Fintype.card (Unit ⊕ (Slot a ⊕ Slot b)) + 1 = 2*(a.leaves+b.leaves)
    simp only [Fintype.card_sum,Fintype.card_unit];omega

def Layout.sk : Layout → Tree
  | .tip _ => .leaf
  | .fork _ a b => .branch a.sk b.sk

def Layout.chains : (u : Layout) → Slot u.sk → List Side
  | .tip w => fun _ => w
  | .fork w a b => Sum.elim (fun _ => w) (Sum.elim a.chains b.chains)

def arrange : (t : Tree) → (Slot t → List Side) → Layout
  | .leaf, f => .tip (f ())
  | .branch a b,f => .fork (f (.inl ())) (arrange a (fun i => f (.inr (.inl i))))
      (arrange b (fun i => f (.inr (.inr i))))

private theorem arrange_layout (l : Layout) : arrange l.sk l.chains = l := by
  induction l with
  | tip => rfl
  | fork w a b ia ib => exact congrArg₂ (Layout.fork w) ia ib

private def packLayout (l : Layout) : Σ t : Tree, Slot t → List Side := ⟨l.sk,l.chains⟩
private def joinLayout (w : List Side) (a b : Σ t : Tree, Slot t → List Side) :
    Σ t : Tree, Slot t → List Side :=
  ⟨.branch a.1 b.1,Sum.elim (fun _ => w) (Sum.elim a.2 b.2)⟩

private theorem pack_arrange (t : Tree) (f : Slot t → List Side) : packLayout (arrange t f) = ⟨t,f⟩ := by
  induction t with
  | leaf => congr 1
  | branch a b ia ib =>
    change joinLayout _ (packLayout (arrange a _)) (packLayout (arrange b _)) = _
    rw [ia,ib]
    apply congrArg (fun g : Slot (.branch a b) → List Side => (⟨.branch a b,g⟩ : Σ t : Tree, Slot t → List Side))
    funext i
    rcases i with (_|i|i) <;> rfl

def treeChainsEquiv : Layout ≃ Σ t : Tree, Slot t → List Side :=
  ⟨packLayout,fun q => arrange q.1 q.2,arrange_layout, fun q => pack_arrange q.1 q.2⟩

private theorem wrap_stats (w : List Side) (s : Span) :
    (wrap w s).skeleton = s.skeleton ∧ (wrap w s).links = w++s.links := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons p w ih => simp [wrap,Span.skeleton,Span.links,ih]

private theorem layout_stats (l : Layout) :
    l.span.skeleton = l.sk ∧
    l.span.links.length = ∑ i, (l.chains i).length ∧
    (l.span.links.map (fun p => p.2.leaves)).sum =
      ∑ i, ((l.chains i).map (fun p => p.2.leaves)).sum := by
  induction l with
  | tip w => simp [Layout.span,Layout.sk,wrap_stats,Layout.chains,Span.skeleton,Span.links,Slot]
  | fork w a b ia ib =>
    simp only [Layout.span,Layout.sk,(wrap_stats _ _).1,(wrap_stats _ _).2,Span.skeleton,Span.links,
      List.length_append,List.map_append,List.sum_append]
    simp only [Layout.sk] at *
    simp only [Layout.chains, Slot, Fintype.sum_sum_type, Sum.elim_inl,Sum.elim_inr,
      Fintype.sum_unique, ia,ib,add_assoc,true_and]

abbrev Code := Σ t : Tree, Slot t → List Side

def build (q : Code) : Painted :=
  spanEquiv.symm (.inr (layoutEquiv.symm (treeChainsEquiv.symm q)))

private theorem build_inj : Function.Injective build :=
  spanEquiv.symm.injective.comp (Sum.inr_injective.comp
    (layoutEquiv.symm.injective.comp treeChainsEquiv.symm.injective))

private theorem build_stats (q : Code) :
    (build q).selected = q.1.leaves ∧
    (build q).tree.leaves = q.1.leaves + ∑ i, ((q.2 i).map (fun p => p.2.leaves)).sum ∧
    (build q).unionSize+2 = (∑ i, (q.2 i).length) + 2*q.1.leaves := by
  obtain ⟨l,rfl⟩ := treeChainsEquiv.surjective q
  unfold build
  rw [treeChainsEquiv.symm_apply_apply]
  change l.span.expand.selected = l.sk.leaves ∧ _ = _ ∧ _ = _
  obtain ⟨e,f,g⟩ := span_statistics l.span
  obtain ⟨a,b,c⟩ := layout_stats l
  rw [a] at e f g
  exact ⟨e, f.trans (congrArg _ c),g.trans (congrArg (·+2*l.sk.leaves) b)⟩

private theorem build_exists {p : Painted} (hp : 0<p.selected) : ∃ q, build q = p := by
  cases e : spanEquiv p with
  | inl t =>
    have h : plain t = p := by
      exact (congrArg spanEquiv.symm e).symm.trans (spanEquiv.symm_apply_apply p)
    rw [← h,(plain_stats t).2.1] at hp; omega
  | inr s =>
    exact ⟨treeChainsEquiv (layoutEquiv s), by simp [build,←e]⟩

/-- Counts use k+1 selected leaves, u unselected leaves, and j unary
vertices. The true edge union then has j+2k edges. -/
abbrev Atom (k u j : ℕ) := {p : Painted // p.selected = k+1 ∧
  p.tree.leaves = k+1+u ∧ p.unionSize=j+2*k}

abbrev Codes (k u j : ℕ) := {q : Code // q.1.leaves=k+1 ∧
  (∑ i, ((q.2 i).map (fun a => a.2.leaves)).sum)=u ∧ (∑ i, (q.2 i).length)=j}

/-- Exact shape-preserving enumeration of the path-union atom by a full
binary skeleton with a list of oriented unmarked subtrees at each node. -/
def atomEquiv (k u j : ℕ) : Codes k u j ≃ Atom k u j :=
  Equiv.ofBijective (fun q => ⟨build q.val, by
    obtain ⟨a,b,c⟩ := build_stats q.val
    obtain ⟨f,g,h⟩ := q.property
    exact ⟨a.trans f, by rw [b,f,g],by omega⟩⟩) (by
    constructor
    · intro q r he
      exact Subtype.ext (build_inj (congrArg Subtype.val he))
    · rintro ⟨p,f,g,h⟩
      obtain ⟨q,rfl⟩ := build_exists (by omega : 0 < p.selected)
      obtain ⟨a,b,c⟩ := build_stats q
      exact ⟨⟨q,⟨a.symm.trans f,by omega,by omega⟩⟩,rfl⟩)

/-- The same sample without conditioning on the size of its union. -/
abbrev Samples (N k : ℕ) := {p : Painted // p.tree.leaves = N ∧ p.selected=k}

private def selectedSet (q : Σ t : Tree, Leaf t → Bool) := univ.filter (fun i => q.2 i = true)

private theorem selected_count (p : Painted) : p.selected = (selectedSet (paintedEquiv p)).card := by
  have H : p.selected = ∑ i : Leaf p.tree, if p.flags i then 1 else 0 := by
    induction p with
    | leaf b => cases b <;> simp [Painted.tree,Painted.selected,Painted.flags,Leaf]
    | branch a b ia ib =>
      simp only [Painted.selected,Painted.tree, Leaf, Fintype.sum_sum_type,Painted.flags,
        Sum.elim_inl,Sum.elim_inr, ia, ib]
  simpa [selectedSet,Finset.sum_boole,paintedEquiv,bundle] using H

private def boolSet (α : Type) [Fintype α] : (α → Bool) ≃ Finset α where
  toFun f := univ.filter (fun i => f i = true)
  invFun a i := decide (i∈a)
  left_inv f := by ext i; simp
  right_inv a := by ext i; simp

private def treeSets : Painted ≃ Σ t : Tree, Finset (Leaf t) :=
  paintedEquiv.trans (Equiv.sigmaCongrRight (fun t => boolSet (Leaf t)))

/-- Disintegration into the original plane tree and an actual subset of
its leaf positions, preserving the tree and every marked flag. -/
def sampleSubset (N k : ℕ) : Samples N k ≃
    Σ t : {t : Tree // t.leaves=N}, {a : Finset (Leaf t.val) // a.card=k} := by
  let B := {q : Σ t : Tree, Finset (Leaf t) // q.1.leaves=N ∧ q.2.card=k}
  let e : Samples N k ≃ B := treeSets.subtypeEquiv (fun p => by
    change (p.tree.leaves=N ∧ p.selected=k) ↔ p.tree.leaves=N ∧ (selectedSet (paintedEquiv p)).card=k
    rw [selected_count])
  exact e.trans {
    toFun := fun q => ⟨⟨q.val.1,q.2.1⟩,⟨q.val.2,q.2.2⟩⟩
    invFun := fun q => ⟨⟨q.1.val,q.2.val⟩,q.1.property,q.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

@[simp] theorem sampleSubset_shape {N k : ℕ} (p : Samples N k) :
    (sampleSubset N k p).1.val = p.val.tree := rfl

@[simp] theorem sampleSubset_marks {N k : ℕ} (p : Samples N k) :
    (sampleSubset N k p).2.val = univ.filter (fun i : Leaf p.val.tree => p.val.flags i=true) := rfl

/-- The denominator counts an unordered subset of distinct leaf positions
for each ordinary plane Catalan shape. -/
theorem sample_count (m k : ℕ) : Nat.card (Samples (m+1) k) = catalan m * (m+1).choose k := by
  let f : Samples (m+1) k ≃ Σ t : Level m, {s : Finset (Leaf t.val) // s.card=k} := sampleSubset _ _
  rw [Nat.card_congr f, Nat.card_eq_fintype_card,Fintype.card_sigma]
  have c (t : Level m) : Fintype.card {a : Finset (Leaf t.val) // a.card=k} = (m+1).choose k := by
    rw [Fintype.card_finset_len,leaf_count,t.2]
  simp [c,level_count]

abbrev Weights (α : Type) [Fintype α] (n : ℕ) := {w : α → ℕ // ∑ i, w i = n}
abbrev OrientedForest (j u : ℕ) := {f : Fin j → Side // ∑ i, (f i).2.leaves = u}
abbrev Forest (j u : ℕ) := {f : Fin j → Tree // ∑ i, (f i).leaves = u}

private def listPieces (α : Type) : (α → List Side) ≃ Σ l : α → ℕ, ∀ i, Fin (l i) → Side :=
  (Equiv.piCongrRight (fun _ : α => @List.equivSigmaTuple Side)).trans {
    toFun := fun f => ⟨fun i => (f i).1,fun i => (f i).2⟩
    invFun := fun q i => ⟨q.1 i,q.2 i⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private theorem sum_get (l : List Side) :
    (∑ i : Fin l.length, (l.get i).2.leaves) = (l.map (fun p => p.2.leaves)).sum := by
  rw [← Fin.sum_ofFn]
  change (List.ofFn ((fun (p : Side) => p.2.leaves) ∘ l.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

private def reindex {α : Type} [Fintype α] {j} (w : Weights α j) :
    (Σ i, Fin (w.val i)) ≃ Fin j := Fintype.equivFinOfCardEq (by simpa using w.2)

private def combine {α : Type} [Fintype α] {j} (w : Weights α j) :
    (∀ i, Fin (w.val i) → Side) ≃ (Fin j → Side) :=
  (Equiv.piCurry (fun _ _ => Side)).symm.trans ((reindex w).arrowCongr (Equiv.refl Side))

private theorem combine_sum {α : Type} [Fintype α] {j} (w : Weights α j)
    (f : ∀ i, Fin (w.val i) → Side) :
    (∑ i, ((combine w f) i).2.leaves) = ∑ i, ∑ t, (f i t).2.leaves := by
  change (∑ i : Fin j, (f ((reindex w).symm i).1 ((reindex w).symm i).2).2.leaves) = _
  rw [Equiv.sum_comp (reindex w).symm (fun v => (f v.1 v.2).2.leaves), Fintype.sum_sigma]

private def chainEquiv (α : Type) [Fintype α] (j u : ℕ) :
    {f : α → List Side // (∑ i, ((f i).map (fun a => a.2.leaves)).sum) = u ∧
       (∑ i, (f i).length) = j} ≃ Weights α j × OrientedForest j u := by
  let B := {q : Σ w : α → ℕ, ∀ i, Fin (w i) → Side //
    (∑ i, ∑ t, (q.2 i t).2.leaves) = u ∧ (∑ i, q.1 i) = j}
  let e : {f : α → List Side // (∑ i, ((f i).map (fun a => a.2.leaves)).sum) = u ∧
       (∑ i, (f i).length) = j} ≃ B := (listPieces α).subtypeEquiv (fun f => by
    change _ ↔ (∑ i, ∑ t, ((f i).get t).2.leaves) = u ∧ (∑ i, (f i).length) = j
    simp only [sum_get])
  let C := Σ w : Weights α j, {f : ∀ i, Fin (w.val i) → Side //
    (∑ i, ∑ t, (f i t).2.leaves) = u}
  let regroup : B ≃ C := {
    toFun := fun q => ⟨⟨q.val.1,q.2.2⟩,⟨q.val.2,q.2.1⟩⟩
    invFun := fun q => ⟨⟨q.1.val,q.2.val⟩,q.2.property,q.1.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact e.trans (regroup.trans (Equiv.sigmaEquivProdOfEquiv
    (fun w => (combine w).subtypeEquiv (fun f => by rw [combine_sum]))))

private def forestSides (j u : ℕ) : OrientedForest j u ≃ (Fin j → Bool) × Forest j u where
  toFun f := ⟨fun i => (f.val i).1, ⟨fun i => (f.val i).2,f.2⟩⟩
  invFun q := ⟨fun i => (q.1 i,q.2.val i),q.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def codeProduct (k u j : ℕ) :
    Codes k u j ≃ Level k × (Sym (Fin (2*k+1)) j × OrientedForest j u) := by
  let B := Σ t : Level k, {f : Slot t.val → List Side //
    (∑ i, ((f i).map (fun a => a.2.leaves)).sum) = u ∧ (∑ i, (f i).length) = j}
  let e : Codes k u j ≃ B := {
    toFun := fun q => ⟨⟨q.val.1,q.2.1⟩,⟨q.val.2,q.2.2⟩⟩
    invFun := fun q => ⟨⟨q.1.val,q.2.val⟩,q.1.property,q.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  apply e.trans
  apply Equiv.sigmaEquivProdOfEquiv
  intro t
  apply (chainEquiv (Slot t.val) j u).trans
  have hc : Fintype.card (Slot t.val) = 2*k+1 := by have h:=slot_count t.val; rw [t.2] at h; omega
  let v := Fintype.equivFinOfCardEq hc
  let z := (Sym.equivNatSumOfFintype (Slot t.val) j).symm
  exact (z.trans (Sym.equivCongr v)).prodCongr (Equiv.refl _)

/-- Exact factorization for arbitrary n,k,j. Forests are ordered lists of j
ordinary plane trees with u leaves in total. The factors separately count the
skeleton, placements of the unary vertices and their left/right choices. -/
theorem atom_count (k u j : ℕ) :
    Nat.card (Atom k u j) = catalan k * (2*k+j).choose j * 2^j * Nat.card (Forest j u) := by
  rw [Nat.card_congr (atomEquiv k u j).symm, Nat.card_congr (codeProduct k u j),
    Nat.card_prod,Nat.card_prod,Nat.card_congr (forestSides j u),Nat.card_prod]
  simp only [Nat.card_eq_fintype_card,level_count,Sym.card_sym_eq_choose,Fintype.card_fin,
    Fintype.card_fun,Fintype.card_bool]
  rw [show 2*k+1+j-1 = 2*k+j by omega]
  ring

private def splitFn {j : ℕ} (f : Fin (j+1) → Tree) : (Fin j → Tree) ⊕ (Fin (j+2) → Tree) :=
  match f 0 with
  | .leaf => .inl (Fin.tail f)
  | .branch a b => .inr (Fin.cons a (Fin.cons b (Fin.tail f)))

private def fuseFn {j : ℕ} : (Fin j → Tree) ⊕ (Fin (j+2) → Tree) → (Fin (j+1) → Tree)
  | .inl f => Fin.cons .leaf f
  | .inr f => Fin.cons (.branch (f 0) (Fin.tail f 0)) (Fin.tail (Fin.tail f))

private theorem fuse_split {j : ℕ} (f : Fin (j+1) → Tree) : fuseFn (splitFn f) = f := by
  cases he : f 0 with
  | leaf => simp only [splitFn,he,fuseFn]; rw [←he,Fin.cons_self_tail]
  | branch a b => simp only [splitFn,he,fuseFn,Fin.cons_zero,Fin.tail_cons]; rw [←he,Fin.cons_self_tail]

private theorem split_fuse {j : ℕ} (p : (Fin j → Tree) ⊕ (Fin (j+2) → Tree)) : splitFn (fuseFn p) = p := by
  cases p <;> simp [splitFn,fuseFn]

private def forestSplit (j u : ℕ) : Forest (j+1) (u+1) ≃ Forest j u ⊕ Forest (j+2) (u+1) := by
  let Old := Fin (j+1) → Tree
  let New := (Fin j → Tree) ⊕ (Fin (j+2) → Tree)
  let e : Old ≃ New := ⟨splitFn,fuseFn,fuse_split,split_fuse⟩
  let P : New → Prop := Sum.elim (fun f => (∑ i, (f i).leaves) = u)
    (fun f => (∑ i, (f i).leaves) = u+1)
  let E : Forest (j+1) (u+1) ≃ {p : New // P p} := e.subtypeEquiv (fun f => by
    change (∑ i, (f i).leaves) = u+1 ↔ P (splitFn f)
    rw [Fin.sum_univ_succ]
    cases he : f 0 with
    | leaf => simp [splitFn,he,P,Tree.leaves,Fin.tail]; omega
    | branch a b =>
      simp only [splitFn,he,P,Sum.elim_inr,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
        Tree.leaves,Fin.tail]
      omega)
  exact E.trans {
    toFun := fun q => match q with
      | ⟨.inl f,h⟩ => .inl ⟨f,h⟩
      | ⟨.inr f,h⟩ => .inr ⟨f,h⟩
    invFun := fun q => match q with
      | .inl f => ⟨.inl f.val,f.property⟩
      | .inr f => ⟨.inr f.val,f.property⟩
    left_inv := by rintro ⟨f|f,h⟩ <;> rfl
    right_inv := by rintro (⟨f,h⟩|⟨f,h⟩) <;> rfl }

private instance forestFinite (j u : ℕ) : Finite (Forest j u) := by
  let encode (f : Forest j u) (i : Fin j) : Σ l : Fin (u+1), Level l := by
    have hb : (f.val i).leaves ≤ u := (single_le_sum (fun k _ => Nat.zero_le ((f.val k).leaves)) (mem_univ i)).trans f.property.le
    have hp := leaf_pos (f.val i)
    exact ⟨⟨(f.val i).leaves-1,by omega⟩,⟨f.val i,by dsimp;omega⟩⟩
  apply Finite.of_injective encode
  intro f g he
  apply Subtype.ext
  funext i
  exact congrArg (fun p : Σ l : Fin (u+1), Level l => p.2.val) (congrFun he i)

private theorem forest_step (j u : ℕ) : Nat.card (Forest (j+1) (u+1)) =
    Nat.card (Forest j u) + Nat.card (Forest (j+2) (u+1)) := by
  rw [Nat.card_congr (forestSplit j u),Nat.card_sum]

private theorem forest_minimal (j : ℕ) : Nat.card (Forest j j) = 1 := by
  let empty : Forest j j := ⟨fun _ => .leaf,by simp [Tree.leaves]⟩
  have eq (f : Forest j j) : f = empty := by
    have he : (∑ _i : Fin j, 1) = ∑ i, (f.val i).leaves := by simp [f.property]
    have h := (sum_eq_sum_iff_of_le (fun (i : Fin j) (_ : i ∈ univ) => leaf_pos (f.val i))).mp he
    apply Subtype.ext
    funext i
    have hi := h i (mem_univ i)
    cases ht : f.val i with
    | leaf => rfl
    | branch a b =>
      rw [ht] at hi
      change 1 = a.leaves+b.leaves at hi
      have := leaf_pos a; have := leaf_pos b; omega
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => (eq a).trans (eq b).symm⟩,⟨empty⟩⟩

private theorem zero_forest (u : ℕ) : Nat.card (Forest 0 (u+1)) = 0 := by
  haveI : IsEmpty (Forest 0 (u+1)) := ⟨fun f => by have h := f.2; simp at h⟩
  exact Nat.card_of_isEmpty

/-- Signed binomial difference for the lattice paths above the diagonal. -/
def ballot (p q : ℕ) : ℤ := ((p+q).choose p : ℤ) - (p+q).choose (p+1)

private theorem ballot_step (a b : ℕ) :
    ballot (a+1) (b+1) = ballot a (b+1) + ballot (a+1) b := by
  unfold ballot
  rw [show a+1+(b+1)=(a+(b+1))+1 by omega, show a+1+b=a+(b+1) by omega]
  rw [Nat.choose_succ_succ (a+(b+1)) a,Nat.choose_succ_succ (a+(b+1)) (a+1)]
  push_cast
  ring

private theorem ballot_edge (a : ℕ) : ballot a (a+1) = 0 := by
  unfold ballot
  have e := Nat.choose_symm (show a ≤ a+(a+1) by omega)
  rw [show a+(a+1)-a=a+1 by omega] at e
  rw [e]; simp

/-- Ordered forests with j+1 components and m internal vertices, counted
from actual trees via the first component's leaf/fork decomposition. -/
theorem forest_ballot (m j : ℕ) :
    (Nat.card (Forest (j+1) (j+1+m)) : ℤ) = ballot (m+j) m := by
  induction m generalizing j with
  | zero => simp [forest_minimal,ballot]
  | succ m ih =>
    induction j with
    | zero =>
      rw [show (0+1)+(m+1)=(m+1)+1 by omega,forest_step,zero_forest,zero_add]
      have e := ih 1
      rw [show 1+1+m=(m+1)+1 by omega] at e
      rw [e]
      simpa [ballot_edge] using (ballot_step m m).symm
    | succ j H =>
      rw [show (j+1+1)+(m+1)=(j+1+(m+1))+1 by omega,forest_step, Nat.cast_add,H]
      have e := ih (j+2)
      rw [show j+2+1+m=j+1+(m+1)+1 by omega] at e
      rw [e]
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using (ballot_step (m+j+1) m).symm

private theorem ballot_times (p q : ℕ) :
    (p+q+1:ℤ) * ballot p q = ((p:ℤ)+1-q) * ((p+q+1).choose (p+1) : ℤ) := by
  have h₁ := congrArg (Nat.cast : ℕ → ℤ) (Nat.succ_mul_choose_eq (p+q) p)
  have h₂ := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq (p+q) (p+1))
  rw [show p+q+1-(p+1)=q by omega] at h₂
  simp only [Nat.cast_mul,Nat.cast_succ,Nat.cast_add,Nat.cast_one] at h₁ h₂
  unfold ballot
  linear_combination h₁ - h₂

/-- The ballot factor as a ratio, cross-multiplied in the natural numbers. -/
theorem forest_closed {j u : ℕ} (hj : 0<j) (hu : j ≤ u) :
    (2*u-j) * Nat.card (Forest j u) = j*(2*u-j).choose u := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hu
  have ht := ballot_times (m+a) m
  rw [← forest_ballot] at ht
  have h₁ : 2*(a+1+m)-(a+1) = m+a+m+1 := by omega
  rw [h₁,show a.succ+m = a+1+m by rfl]
  have h₂ : m+a+1 = a+1+m := by omega
  rw [h₂] at ht
  zify
  push_cast at ht ⊢
  linarith

theorem atom_closed {j u : ℕ} (k : ℕ) (hj : 0<j) (hu : j ≤ u) :
    (2*u-j)*Nat.card (Atom k u j) =
      catalan k * (2*k+j).choose j * 2^j * (j*(2*u-j).choose u) := by
  rw [atom_count, ← forest_closed hj hu]
  ring

theorem atom_all_marked (k j : ℕ) : Nat.card (Atom k 0 j) = if j=0 then catalan k else 0 := by
  by_cases hj : j=0
  · subst j; rw [atom_count,forest_minimal]; simp
  · haveI : IsEmpty (Forest j 0) := ⟨fun f => by
      let i : Fin j := ⟨0,Nat.pos_of_ne_zero hj⟩
      have := (leaf_pos (f.val i)).trans_le ((single_le_sum (fun l _ => Nat.zero_le ((f.val l).leaves))
        (mem_univ i)).trans f.2.le)
      omega⟩
    simp [atom_count,Nat.card_of_isEmpty,hj]

theorem atom_impossible {u j : ℕ} (k : ℕ) (h : u < j ∨ (j=0 ∧ 0<u)) :
    Nat.card (Atom k u j) = 0 := by
  haveI : IsEmpty (Forest j u) := ⟨fun f => by
    have he : (∑ _i : Fin j, (1:ℕ)) ≤ ∑ i, (f.val i).leaves := sum_le_sum (fun i _ => leaf_pos (f.val i))
    have hl : j ≤ u := by simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_id,mul_one,f.2] using he
    rcases h with h|⟨rfl,hu⟩
    · omega
    · have e := f.2; simp at e; omega⟩
  simp [atom_count,Nat.card_of_isEmpty]

/-- Each positive marked subtree contains its skeleton edges. -/
theorem minimum_union (p : Painted) (hp : 0<p.selected) :
    2*p.selected ≤ p.unionSize+2 := by
  obtain ⟨q,rfl⟩ := build_exists hp
  obtain ⟨a,_,c⟩ := build_stats q
  rw [a,c]
  omega

end
end Research.MultiMarked
