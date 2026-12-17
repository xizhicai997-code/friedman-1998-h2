import CatalogProof
import VB01
import CB01
namespace B01
theorem band : Fast.BandOK 8800001 9680001 :=
  Fast.replaySound (base := 3912630) (Catalog.auditSound certified) checked
end B01
