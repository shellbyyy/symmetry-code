module Sym.Equiv where
-- module for chapter 2.9 Equivalences

open import Sym.Sum
open import Sym.Prod
open import Sym.Id
open import Agda.Primitive

-- definition 2.9.1
module _
  where
    -- meant as isContr(X) = Sum (c : X) ((x : X) -> (c ＝ x))
    isContr : ∀ {ℓ} (X : Set ℓ) -> Set ℓ
    isContr X = Σ X (λ c → (x : X) -> (c ＝ x))

module _
  where
    --FIXME: weird warning because of instance argument? how to use -> possible?
    singleton : ∀ {ℓ} (X : Set ℓ) -> (a : X) -> Set ℓ
    singleton X a = Σ X (λ x → (a ＝ x))

-- lemma 2.9.2
module Lemma292
  where
    it : ∀ {ℓ} (X : Set ℓ) -> (a : X) -> isContr(singleton X a)
    it X a = (a , refl a) , (λ {(x , refl a) → refl'})

-- lemma 2.9.3
module _
  where
    preImage : ∀ {ℓ} {X : Set ℓ} -> {Y : Set ℓ} -> (f : X -> Y) -> (y : Y) -> Set ℓ
    preImage {ℓ} {X} f y = Σ X (λ x -> (y ＝ (f x)))

    isEquiv : ∀ {ℓ} {X : Set ℓ} -> { Y : Set ℓ} -> (f : X -> Y ) -> Set ℓ
    isEquiv {ℓ} {X} {Y} f = Π Y (λ y -> isContr(preImage f y))
