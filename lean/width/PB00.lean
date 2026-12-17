import CatalogProof
import VB00
import CB00
namespace B00
theorem band : Fast.BandOK 8000000 8800000 :=
  Fast.replaySound (base := 3517998) (Catalog.auditSound certified) checked
end B00
