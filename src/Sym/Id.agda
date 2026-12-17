module Sym.Id where

open import Sym.Nat using (Nat; zero; suc; one)
open import Sym.Op using (id; id')

open import Agda.Primitive

module _
    {ℓ : Level}
    {A : Set ℓ}
  where

    data Id : A -> A -> Set ℓ where
        refl : (a : A) -> Id a a

    refl' : {a : A} -> Id a a
    refl' {a} = refl a

    -- TODO: maybe swap refl and refl' because it is defined in stdlib and would be the same as id
    -- data Id {ℓ : Level} {A : Set ℓ} (a : A) : A -> Set ℓ where
    --     instance refl : Id a a

    infix 6 _==_
    _==_ :  A → A → Set ℓ
    (a == b) = Id a b

module _ 
    {ℓ : Level}
    {A : Set ℓ}
  where
    -- FIXME: why is there a unresolved meta variable error if setting abc in module above????
    -- ooh because some like c : A are not used sometimes? But that would be a very stupid error??!
    sym : {a b : A} -> (Id a b) -> (Id b a)
    sym (refl a) = refl a

    trans : {a b c : A} -> (Id a b) -> (Id b c) -> (Id a c)
    trans (refl a) p = p
    -- trans (refl a) (refl a) = (refl a)

    _∘_ : {a b c : A} -> (Id b c) -> (Id a b) -> (Id a c)
    _∘_ y x = trans x y

    trp : {ℓ' : Level} -> {a b : A} -> (T : A -> Set ℓ') -> (Id a b) -> (T a) -> (T b)
    trp _ (refl a) = id

-- exercise 2.5.3
module _
    {ℓ : Level}
    {A : Set ℓ}
    {a b c d : A}
  where
    e-1 : (p : a == b) -> (((refl b) ∘ p) == p)
    e-1 (refl b) = refl (refl b)

    e-2 : (p : a == b) -> ((p ∘ (refl a)) == p)
    e-2 (refl a) = refl (refl a)

    e-3 : (p : a == b) -> (q : b == c) -> (r : c == d) -> ((r ∘ (q ∘ p)) == ((r ∘ q) ∘ p))
    e-3 (refl a) (refl a) (refl a) = refl (refl a)

    e-4 : (p : a == b) -> (((sym p) ∘ p) == (refl a))
    e-4 (refl a) = refl (refl a)

    e-5 : (p : a == b) -> ((p ∘ (sym p)) == (refl b))
    e-5 (refl b) = refl (refl b)

    e-6 : (p : a == b) -> ((sym (sym p)) == p)
    e-6 (refl a) = refl (refl a)

-- exercise 2.5.5
module _exercise
    {ℓ ℓ' : Level}
    {X : Set ℓ}
    {T : X -> Set ℓ'} 
    {a b c : X}
  where
    -- stolen from https://agda.github.io/agda-stdlib/v2.1/Function.Base.html#1136
    _∘'_ : ∀ {la lb lc : Level} {A : Set la} {B : A → Set lb} {C : {x : A} → B x → Set lc} →
          (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) →
          ((x : A) → C (g x))
    f ∘' g = λ x → f (g x)

    it : (e : a == b) -> (e' : b == c) -> ((trp T (e' ∘ e)) == ((trp T e' ) ∘' (trp T e)))
    it (refl a) (refl a) = refl (id' (T a))


-- exercise 2.5.6
module _exercise'
    {ℓ ℓ' : Level}
    {X : Set ℓ}
    {Y : Set ℓ'}
    {a b c : X}
  where
    -- TODO: how to make const type family easier?
    Y' : X -> Set ℓ'
    Y' _ = Y

    it : (p : a == b) -> ((trp Y' p) ==(id' Y))
    it (refl a) = refl (id' Y)


≡-uniq : ∀ {ℓ} {X : Set ℓ} -> {x y z : X} -> (a : Id x x) -> (b : Id x x) -> Id a b
≡-uniq {ℓ} {X} {x} (refl x) (refl x) = refl'

n6_eq_suc5 : Sym.Nat.n6 == suc Sym.Nat.n5
n6_eq_suc5 = refl'

